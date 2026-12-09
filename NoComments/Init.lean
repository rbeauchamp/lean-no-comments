import NoComments.Config

namespace NoComments.Init

open NoComments

private def isRegularFileNoSymlink (path : System.FilePath) : IO Bool := do
  match ← path.symlinkMetadata.toBaseIO with
  | .ok m => return m.type == .file
  | .error _ => return false

private def dirOfTrackedLakefile (relPath : String) : Except String String :=
  if relPath == "lakefile.toml" || relPath == "lakefile.lean" then
    .ok "."
  else if relPath.endsWith "/lakefile.toml" || relPath.endsWith "/lakefile.lean" then
    Config.normalizeRelDir "discovered workspace" (relPath.dropEnd 14).toString
  else
    .error s!"unexpected lakefile path '{relPath}'"

def discoverWorkspaceDirs (repoRoot : System.FilePath) : IO (Array String) := do
  let out ← IO.Process.output {
    cmd := "git"
    args := #[
      "-C", repoRoot.toString,
      "ls-files", "--full-name", "-z", "--",
      "lakefile.toml", "lakefile.lean",
      "*/lakefile.toml", "*/lakefile.lean"
    ]
  }
  if out.exitCode != 0 then
    throw <| IO.userError
      s!"git ls-files failed while discovering Lake workspaces in {repoRoot}: {out.stderr.trimAscii.toString}"
  let mut dirs : Array String := #[]
  for part in out.stdout.splitOn "\x00" do
    if part != "" then
      match dirOfTrackedLakefile part with
      | .ok d =>
        unless dirs.contains d do
          dirs := dirs.push d
      | .error e =>
        throw <| IO.userError e
  unless dirs.contains "." do
    let hasRootToml ← isRegularFileNoSymlink (repoRoot / "lakefile.toml")
    let hasRootLean ← isRegularFileNoSymlink (repoRoot / "lakefile.lean")
    if hasRootToml || hasRootLean then
      dirs := dirs.push "."
  if dirs.isEmpty then
    throw <| IO.userError
      s!"no Lake workspace (lakefile.toml or lakefile.lean) found in {repoRoot}"
  return dirs.qsort fun a b =>
    if a == "." then b != "."
    else if b == "." then false
    else a < b

private def nestedChildPrefix? (parent child : String) : Option String :=
  if parent == child then
    none
  else if parent == "." then
    some (child ++ "/")
  else if child.startsWith (parent ++ "/") then
    some ((child.drop (parent.length + 1)).toString ++ "/")
  else
    none

private def pruneNestedPrefixes (prefixes : Array String) : Array String :=
  let minimal := prefixes.filter fun p =>
    !prefixes.any fun q => q != p && p.startsWith q
  minimal.qsort (· < ·)

private def formatJsonStringArray (xs : Array String) : String :=
  let items := xs.map fun s => Lean.Json.compress (Lean.Json.str s)
  "[" ++ String.intercalate ", " items.toList ++ "]"

def formatConfigJson (cfg : Config.RepoConfig) : String :=
  let wsBlocks := cfg.workspaces.map fun ws =>
    String.intercalate "\n" [
      "    {",
      s!"      \"dir\": {Lean.Json.compress (Lean.Json.str ws.dir)},",
      s!"      \"srcDir\": {Lean.Json.compress (Lean.Json.str ws.srcDir)},",
      s!"      \"lakeArgs\": {formatJsonStringArray ws.lakeArgs},",
      s!"      \"toolPrefixes\": {formatJsonStringArray ws.toolPrefixes},",
      s!"      \"excludePrefixes\": {formatJsonStringArray ws.excludePrefixes}",
      "    }"
    ]
  let wsSection := String.intercalate ",\n" wsBlocks.toList
  let exclBlocks := cfg.exclude.map fun rule =>
    String.intercalate "\n" [
      "    {",
      s!"      \"prefix\": {Lean.Json.compress (Lean.Json.str rule.prefix_)},",
      s!"      \"reason\": {Lean.Json.compress (Lean.Json.str rule.reason)}",
      "    }"
    ]
  let exclLine :=
    if exclBlocks.isEmpty then
      "  \"exclude\": [],"
    else
      "  \"exclude\": [\n" ++ String.intercalate ",\n" exclBlocks.toList ++ "\n  ],"
  String.intercalate "\n" [
    "{",
    "  \"workspaces\": [",
    wsSection,
    "  ],",
    exclLine,
    s!"  \"ratchet\": {Lean.Json.compress (Lean.Json.str cfg.ratchet)}",
    "}"
  ] ++ "\n"

def buildInitConfig (workspaceDirs : Array String) (rawRatchet : String) :
    Except String (Config.RepoConfig × String) := do
  let ratchet ← Config.normalizeRelFile "config.ratchet" rawRatchet
  let mut workspaces := Array.emptyWithCapacity workspaceDirs.size
  for dir in workspaceDirs do
    let mut nested : Array String := #[]
    for other in workspaceDirs do
      if let some pfx := nestedChildPrefix? dir other then
        unless nested.contains pfx do
          nested := nested.push pfx
    workspaces := workspaces.push {
      dir
      srcDir := "."
      lakeArgs := #[]
      toolPrefixes := #[]
      excludePrefixes := pruneNestedPrefixes nested
    }
  let candidate : Config.RepoConfig := {
    workspaces
    exclude := #[]
    ratchet
  }
  let rendered := formatConfigJson candidate
  let parsed ← Lean.Json.parse rendered >>= Config.parseConfigJson
  return (parsed, rendered)

def checkWriteTarget (label : String) (path : System.FilePath) (force : Bool) : IO Unit := do
  match ← path.symlinkMetadata.toBaseIO with
  | .error (.noFileOrDirectory ..) =>
    pure ()
  | .error err =>
    throw <| IO.userError s!"cannot inspect {label} {path}: {err}"
  | .ok m =>
    unless m.type == .file do
      throw <| IO.userError s!"refusing to overwrite non-regular {label}: {path}"
    unless force do
      throw <| IO.userError s!"{label} already exists: {path} (pass --force to overwrite)"

private def appendPathSeg (base : System.FilePath) (seg : String) : System.FilePath :=
  if base.toString == "/" then
    System.FilePath.mk ("/" ++ seg)
  else
    base / System.FilePath.mk seg

private def checkSafeParentSegs (label : String) (base : System.FilePath) (segs : List String) :
    IO Unit := do
  let mut cur := base
  for seg in segs do
    cur := appendPathSeg cur seg
    match ← cur.symlinkMetadata.toBaseIO with
    | .error (.noFileOrDirectory ..) =>
      break
    | .error err =>
      throw <| IO.userError s!"cannot inspect parent directory for {label} {cur}: {err}"
    | .ok m =>
      unless m.type == .dir do
        throw <| IO.userError
          s!"refusing to write {label} through symlink or non-directory: {cur}"

def checkSafeRepoRelParents (label : String) (repoRoot : System.FilePath) (relFile : String) :
    IO Unit :=
  checkSafeParentSegs label repoRoot ((relFile.splitOn "/").dropLast)

private def cleanAbsoluteComponents (label raw : String) : Except String (List String) := do
  if raw == "" then
    throw s!"{label} must not be empty"
  if Config.hasControlOrSlashIssue raw || !raw.startsWith "/" || raw.endsWith "/" then
    throw s!"{label} '{raw}' must be a clean absolute file path"
  let mut clean : Array String := #[]
  for seg in (raw.drop 1).toString.splitOn "/" do
    if seg == "" || seg == "." then
      pure ()
    else if seg == ".." then
      throw s!"{label} '{raw}' contains invalid path segment '..'"
    else
      clean := clean.push seg
  if clean.isEmpty then
    throw s!"{label} '{raw}' must name a file"
  return clean.toList

private def joinSegs (base : System.FilePath) (segs : List String) : System.FilePath :=
  segs.foldl appendPathSeg base

private def joinFromRoot (segs : List String) : System.FilePath :=
  joinSegs (System.FilePath.mk "/") segs

def resolveInitConfigPath (repoRoot : System.FilePath) (configOpt : Option String) :
    IO System.FilePath := do
  match configOpt with
  | none =>
    return repoRoot / ".no-comments.json"
  | some raw =>
    if (System.FilePath.mk raw).isAbsolute then
      let segs ← match cleanAbsoluteComponents "config path" raw with
        | .ok s => pure s
        | .error e => throw <| IO.userError e
      checkSafeParentSegs "config file" (System.FilePath.mk "/") segs.dropLast
      return joinFromRoot segs
    else
      let rel ← match Config.normalizeRelFile "config path" raw with
        | .ok r => pure r
        | .error e => throw <| IO.userError e
      checkSafeRepoRelParents "config file" repoRoot rel
      return repoRoot / rel

private def canonicalTargetAux : List String → List String → IO System.FilePath
  | [], tail => do
    let realRoot ← IO.FS.realPath (System.FilePath.mk "/")
    return joinSegs realRoot tail
  | last :: rest, tail => do
    let cur := joinFromRoot (last :: rest).reverse
    if ← cur.pathExists then
      let realCur ← IO.FS.realPath cur
      return joinSegs realCur tail
    else
      canonicalTargetAux rest (last :: tail)

def canonicalTargetPath (path : System.FilePath) : IO System.FilePath := do
  let segs ← match cleanAbsoluteComponents "target path" path.toString with
    | .ok s => pure s
    | .error e => throw <| IO.userError e
  canonicalTargetAux segs.reverse []

def writeFileStrict (path : System.FilePath) (content : String) : IO Unit := do
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeFile path content

end NoComments.Init
