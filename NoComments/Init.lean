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
    unless force do
      throw <| IO.userError s!"{label} already exists: {path} (pass --force to overwrite)"
    unless m.type == .file do
      throw <| IO.userError s!"refusing to overwrite non-regular {label}: {path}"

def checkSafeRepoRelParents (label : String) (repoRoot : System.FilePath) (relFile : String) :
    IO Unit := do
  let segs := (relFile.splitOn "/").dropLast
  let mut cur := repoRoot
  for seg in segs do
    cur := cur / seg
    match ← cur.symlinkMetadata.toBaseIO with
    | .error (.noFileOrDirectory ..) =>
      break
    | .error err =>
      throw <| IO.userError s!"cannot inspect parent directory for {label} {cur}: {err}"
    | .ok m =>
      unless m.type == .dir do
        throw <| IO.userError
          s!"refusing to write {label} through symlink or non-directory: {cur}"

def writeFileStrict (path : System.FilePath) (content : String) : IO Unit := do
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeFile path content

end NoComments.Init
