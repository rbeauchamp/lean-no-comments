import Lean
import NoComments.Core

namespace NoComments.Runner

open NoComments

def nameToJson (n : Lean.Name) : Lean.Json :=
  let rec go : Lean.Name → List Lean.Json → List Lean.Json
    | .anonymous, acc => acc
    | .str pre s, acc => go pre (Lean.Json.str s :: acc)
    | .num pre k, acc => go pre (Lean.Json.num (Lean.JsonNumber.fromNat k) :: acc)
  Lean.Json.arr (go n []).toArray

def nameFromJson? : Lean.Json → Except String Lean.Name
  | .arr elems =>
    elems.foldlM (init := Lean.Name.anonymous) fun acc elem =>
      match elem with
      | .str s => pure (Lean.Name.str acc s)
      | .num ⟨Int.ofNat k, 0⟩ => pure (Lean.Name.num acc k)
      | other => throw s!"expected string or natural number name component, got '{other}'"
  | j@(.str _) => Lean.Name.fromJson? j
  | other => throw s!"expected structured `Name` array or string, got '{other}'"

def getOptionalField (j : Lean.Json) (key : String) : Except String (Option Lean.Json) :=
  match j with
  | .obj kvs =>
    match kvs.get? key with
    | none => pure none
    | some .null => pure none
    | some v => pure (some v)
  | _ => throw "object expected"

private def getObjOptField {α : Type} [Lean.FromJson α] (j : Lean.Json) (key : String) (default : α) :
    Except String α :=
  match j with
  | .obj kvs =>
    match kvs.get? key with
    | none => pure default
    | some v => Lean.fromJson? v
  | _ => throw "object expected"

def importToJson (imp : Lean.Import) : Lean.Json :=
  Lean.Json.mkObj [
    ("module", nameToJson imp.module),
    ("importAll", Lean.toJson imp.importAll),
    ("isExported", Lean.toJson imp.isExported),
    ("isMeta", Lean.toJson imp.isMeta)
  ]

def importFromJson? (j : Lean.Json) : Except String Lean.Import := do
  let moduleJson ← j.getObjVal? "module"
  let module ← nameFromJson? moduleJson
  let importAll ← getObjOptField j "importAll" false
  let isExported ← getObjOptField j "isExported" true
  let isMeta ← getObjOptField j "isMeta" false
  return { module, importAll, isExported, isMeta }

def moduleHeaderToJson (hdr : Lean.ModuleHeader) : Lean.Json :=
  Lean.Json.mkObj [
    ("imports", Lean.Json.arr (hdr.imports.map importToJson)),
    ("isModule", Lean.toJson hdr.isModule)
  ]

def moduleHeaderFromJson? (j : Lean.Json) : Except String Lean.ModuleHeader := do
  let importsJson ← j.getObjVal? "imports"
  let importsArr ← importsJson.getArr?
  let imports ← importsArr.mapM importFromJson?
  let isModule ← j.getObjValAs? Bool "isModule"
  return { imports, isModule }

def nameMapToJson {α : Type} [Lean.ToJson α] (m : Lean.NameMap α) : Lean.Json :=
  let entries := m.foldl (init := #[]) fun acc k v => acc.push (k, v)
  let sorted := entries.qsort fun a b => Lean.Name.lt a.1 b.1
  Lean.Json.arr <| sorted.map fun (k, v) => Lean.Json.arr #[nameToJson k, Lean.toJson v]

def nameMapFromJson? {α : Type} [Lean.FromJson α] : Lean.Json → Except String (Lean.NameMap α)
  | .arr entries =>
    entries.foldlM (init := {}) fun m entry => do
      let pair ← entry.getArr?
      if h : pair.size = 2 then
        let k ← nameFromJson? pair[0]
        let v ← Lean.fromJson? pair[1]
        return m.insert k v
      else
        throw s!"expected [name, value] pair in NameMap, got '{entry}'"
  | j@(.obj _) => Lean.NameMap.fromJson? j
  | other => throw s!"expected `NameMap` array or object, got '{other}'"

def leanOptionsToJson (opts : Lean.LeanOptions) : Lean.Json :=
  nameMapToJson opts.values

def leanOptionsFromJson? (j : Lean.Json) : Except String Lean.LeanOptions :=
  Lean.LeanOptions.mk <$> nameMapFromJson? j

def moduleSetupToJson (s : Lean.ModuleSetup) : Lean.Json :=
  let base : List (String × Lean.Json) := [
    ("name", nameToJson s.name),
    ("isModule", Lean.toJson s.isModule),
    ("importArts", nameMapToJson s.importArts),
    ("dynlibs", Lean.toJson s.dynlibs),
    ("plugins", Lean.toJson s.plugins),
    ("options", leanOptionsToJson s.options)
  ]
  let withPkg := match s.package? with
    | some pkg => ("package", Lean.toJson pkg) :: base
    | none => base
  let withImports := match s.imports? with
    | some imps => ("imports", Lean.Json.arr (imps.map importToJson)) :: withPkg
    | none => withPkg
  Lean.Json.mkObj withImports

def moduleSetupFromJson? (j : Lean.Json) : Except String Lean.ModuleSetup := do
  let name ← j.getObjVal? "name" >>= nameFromJson?
  let package? : Option Lean.PkgId ← match ← getOptionalField j "package" with
    | none => pure none
    | some v => some <$> Lean.fromJson? v
  let isModule ← j.getObjValAs? Bool "isModule"
  let imports? ← match ← getOptionalField j "imports" with
    | none => pure none
    | some v =>
      let arr ← v.getArr?
      some <$> arr.mapM importFromJson?
  let importArts : Lean.NameMap Lean.ImportArtifacts ← j.getObjVal? "importArts" >>= nameMapFromJson?
  let dynlibs ← j.getObjValAs? (Array System.FilePath) "dynlibs"
  let plugins ← j.getObjValAs? (Array Lean.Plugin) "plugins"
  let options ← j.getObjVal? "options" >>= leanOptionsFromJson?
  return { name, package?, isModule, imports?, importArts, dynlibs, plugins, options }

structure WorkerRequest where
  relPath : String
  absFile : String
  leanPath : String
  leanSysroot : String
  setup : Lean.ModuleSetup
  stripLakePlugin : Bool := true
  lakePkgDir? : Option String := none
  deriving Inhabited

instance : Lean.ToJson WorkerRequest where
  toJson req :=
    let base : List (String × Lean.Json) := [
      ("relPath", Lean.toJson req.relPath),
      ("absFile", Lean.toJson req.absFile),
      ("leanPath", Lean.toJson req.leanPath),
      ("leanSysroot", Lean.toJson req.leanSysroot),
      ("setup", moduleSetupToJson req.setup),
      ("stripLakePlugin", Lean.toJson req.stripLakePlugin)
    ]
    let withPkgDir := match req.lakePkgDir? with
      | some d => ("lakePkgDir", Lean.toJson d) :: base
      | none => base
    Lean.Json.mkObj withPkgDir

instance : Lean.FromJson WorkerRequest where
  fromJson? j := do
    let relPath ← j.getObjValAs? String "relPath"
    let absFile ← j.getObjValAs? String "absFile"
    let leanPath ← j.getObjValAs? String "leanPath"
    let leanSysroot ← j.getObjValAs? String "leanSysroot"
    let setup ← j.getObjVal? "setup" >>= moduleSetupFromJson?
    let stripLakePlugin ← getObjOptField j "stripLakePlugin" true
    let lakePkgDir? ← match ← getOptionalField j "lakePkgDir" with
      | none => pure none
      | some v => some <$> Lean.fromJson? v
    return { relPath, absFile, leanPath, leanSysroot, setup, stripLakePlugin, lakePkgDir? }

structure LoopRequest where
  reqId : Nat
  request : WorkerRequest
  cachePrefixLens : Array Nat := #[]
  deriving Inhabited, Lean.ToJson, Lean.FromJson

structure WireComment where
  kind : String
  startLine : Nat
  endLine : Nat
  fingerprint : String
  deriving Inhabited, Lean.ToJson, Lean.FromJson

structure LoopResponse where
  reqId : Nat
  relPath : String
  ok : Bool
  comments : Array WireComment := #[]
  error? : Option String := none
  envPrivateBytes : Nat := 0
  envDeltaTotalBytes : Nat := 0
  reusedEnv : Bool := false
  retryFresh : Bool := false
  deriving Inhabited, Lean.ToJson, Lean.FromJson

private def remapIOErrorFile (fromPath toPath : String) : IO.Error → IO.Error
  | .alreadyExists (some fn) code details =>
    .alreadyExists (some (if fn == fromPath then toPath else fn)) code details
  | .interrupted fn code details =>
    .interrupted (if fn == fromPath then toPath else fn) code details
  | .noFileOrDirectory fn code details =>
    .noFileOrDirectory (if fn == fromPath then toPath else fn) code details
  | .invalidArgument (some fn) code details =>
    .invalidArgument (some (if fn == fromPath then toPath else fn)) code details
  | .permissionDenied (some fn) code details =>
    .permissionDenied (some (if fn == fromPath then toPath else fn)) code details
  | .resourceExhausted (some fn) code details =>
    .resourceExhausted (some (if fn == fromPath then toPath else fn)) code details
  | .inappropriateType (some fn) code details =>
    .inappropriateType (some (if fn == fromPath then toPath else fn)) code details
  | .noSuchThing (some fn) code details =>
    .noSuchThing (some (if fn == fromPath then toPath else fn)) code details
  | .userError msg =>
    if msg == s!"Tried to read file '{fromPath}' containing non UTF-8 data." then
      .userError s!"Tried to read file '{toPath}' containing non UTF-8 data."
    else
      .userError msg
  | e@(.alreadyExists none _ _)
  | e@(.invalidArgument none _ _)
  | e@(.permissionDenied none _ _)
  | e@(.resourceExhausted none _ _)
  | e@(.inappropriateType none _ _)
  | e@(.noSuchThing none _ _)
  | e@(.otherError _ _)
  | e@(.resourceBusy _ _)
  | e@(.resourceVanished _ _)
  | e@(.unsupportedOperation _ _)
  | e@(.hardwareFault _ _)
  | e@(.unsatisfiedConstraints _ _)
  | e@(.illegalOperation _ _)
  | e@(.protocolError _ _)
  | e@(.timeExpired _ _)
  | e@(.unexpectedEof) => e

private unsafe def evalIncludeFilePathImpl (stx : Lean.Syntax) :
    Lean.Elab.Term.TermElabM System.FilePath :=
  Lean.Elab.Term.evalTerm System.FilePath (Lean.mkConst ``System.FilePath) stx

@[implemented_by evalIncludeFilePathImpl]
private def evalIncludeFilePath (_stx : Lean.Syntax) :
    Lean.Elab.Term.TermElabM System.FilePath :=
  Lean.throwError "include_str path evaluator unavailable"

private def relativeIncludeDisplayPath (relPath : String) (relArg : System.FilePath) :
    System.FilePath :=
  match (System.FilePath.mk relPath).parent with
  | some relDir => relDir / relArg
  | none => if relArg.toString.isEmpty then System.FilePath.mk "." else relArg

private def elabIncludeStrWithRelDiag (resolvedFileName relPath : String) :
    Lean.Elab.Term.TermElab
  | `(include_str $path:term), _ => do
    let argPath ← evalIncludeFilePath path
    let ctx ← readThe Lean.Core.Context
    let srcPath := System.FilePath.mk ctx.fileName
    let some srcDir := srcPath.parent
      | Lean.throwError "cannot compute parent directory of `{srcPath}`"
    let fullPath := srcDir / argPath
    let displayPath? : Option System.FilePath :=
      if ctx.fileName == resolvedFileName && !argPath.isAbsolute then
        some (relativeIncludeDisplayPath relPath argPath)
      else
        none
    let content ← liftM (m := IO) do
      try
        IO.FS.readFile fullPath
      catch err =>
        match displayPath? with
        | some displayPath => throw (remapIOErrorFile fullPath.toString displayPath.toString err)
        | none => throw err
    return Lean.mkStrLit content
  | _, _ => Lean.Elab.throwUnsupportedSyntax

private def installIncludeStrRelDiag (resolvedFileName relPath : String)
    (env : Lean.Environment) : Lean.Environment :=
  Lean.Elab.Term.termElabAttribute.ext.modifyState env fun st =>
    match st.table.find? ``Lean.includeStr with
    | none => st
    | some entries =>
      let entries' := entries.map fun entry =>
        if entry.declName == ``Lean.Elab.Term.elabIncludeStr then
          { entry with value := elabIncludeStrWithRelDiag resolvedFileName relPath }
        else
          entry
      { st with table := st.table.insert ``Lean.includeStr entries' }

private def formatErrors (resolvedFileName rawFileName relPath : String)
    (msgs : Lean.MessageLog) : IO String := do
  let errMsgs := msgs.reportedPlusUnreported.toList.filter (·.severity == .error)
  let lines ← errMsgs.mapM fun m => do
    let sm ← m.serialize
    let isTargetFile := sm.fileName == resolvedFileName || sm.fileName == rawFileName
    let sm := if isTargetFile then { sm with fileName := relPath } else sm
    return sm.toString
  return String.intercalate "\n" lines

private def mkParserCtx (inputCtx : Lean.Parser.InputContext) (cmdState : Lean.Elab.Command.State) :
    Lean.Parser.ParserContextCore :=
  let scope := cmdState.scopes.head!
  { toInputContext := inputCtx
    toParserModuleContext :=
      { env := cmdState.env
        options := scope.opts
        currNamespace := scope.currNamespace
        openDecls := scope.openDecls }
    toCacheableParserContext := { prec := 0 }
    tokens := Lean.Parser.getTokenTable cmdState.env }

private def appendErrorMessages (acc msgs : Lean.MessageLog) : Lean.MessageLog :=
  if msgs.hasErrors then acc ++ msgs else acc

private def collectSnapshotErrors
    (tasks : Array (Lean.Language.SnapshotTask Lean.Language.SnapshotTree))
    (acc : Lean.MessageLog) : Lean.MessageLog :=
  if tasks.isEmpty then acc
  else
    let tree := Lean.Language.SnapshotTree.mk { diagnostics := .empty } tasks
    tree.getAll.foldl (init := acc) fun logs snap =>
      appendErrorMessages logs snap.diagnostics.msgLog

private partial def collectFrontendCommands (inputCtx : Lean.Parser.InputContext)
    (acc : Array Core.CommandRange) (errMsgs : Lean.MessageLog) :
    Lean.Elab.Frontend.FrontendM (Array Core.CommandRange × Lean.MessageLog) := do
  let stBefore ← get
  let prevPos := stBefore.parserState.pos
  let pmCtx := mkParserCtx inputCtx stBefore.commandState
  let (cmd, ps, parseMsgs) :=
    Lean.Parser.parseCommand inputCtx pmCtx.toParserModuleContext stBefore.parserState .empty
  let messages := stBefore.commandState.messages ++ parseMsgs
  modify fun s => {
    s with
    cmdPos := prevPos
    parserState := ps
    commandState := { s.commandState with messages }
  }
  Lean.Elab.Frontend.elabCommandAtFrontend cmd
  let done := Lean.Parser.isTerminalCommand cmd
  let stAfter ← get
  let nextPos := stAfter.parserState.pos
  let acc := acc.push { ctx := pmCtx, prevPos, nextPos, stx := cmd }
  let errMsgs := appendErrorMessages errMsgs parseMsgs
  let errMsgs := appendErrorMessages errMsgs stAfter.commandState.messages
  let errMsgs := collectSnapshotErrors stAfter.commandState.snapshotTasks errMsgs
  unless stAfter.commandState.snapshotTasks.isEmpty do
    modify fun s => { s with commandState := { s.commandState with snapshotTasks := #[] } }
  if done then
    return (acc, errMsgs)
  else
    collectFrontendCommands inputCtx acc errMsgs

private def applyWorkerOptionOverrides (base : Lean.Options) : Lean.Options :=
  let o1 := base.setBool `Elab.async false
  let o2 := o1.setBool `debug.byAsSorry true
  let o3 := o2.setBool `debug.skipKernelTC true
  let o4 := o3.setBool `warn.sorry false
  let o5 := o4.setBool `warningAsError false
  o5.setBool `linter.all false

def isLakeSharedPlugin (p : Lean.Plugin) : Bool :=
  (p.path.fileName.getD "").startsWith "libLake_shared"

private unsafe def enableInitializersImpl : IO Unit :=
  Lean.enableInitializersExecution

@[implemented_by enableInitializersImpl]
private def enableInitializers : IO Unit := pure ()

private structure ProcessRuntimeKey where
  leanSysroot : String
  leanPath : String
  dynlibs : Array String
  plugins : Array (String × Option String)
  deriving BEq

private structure HeaderCacheKey where
  procKey : ProcessRuntimeKey
  isModule : Bool
  inServer : Bool
  imports : Array Lean.Import
  optionsJson : String
  importArtsJson : String
  deriving BEq

private structure PrefixCacheEntry where
  level : Lean.OLeanLevel
  imports : Array Lean.Import
  state : Lean.ImportState
  artChecks : Array (Lean.Name × Option (Array (Array System.FilePath)))
  privateBytes : Nat
  totalBytes : Nat

private structure BoundWorkerState where
  procKey : ProcessRuntimeKey
  lastKey : HeaderCacheKey
  lastEnv : Lean.Environment
  prefixes : Array PrefixCacheEntry
  runtimeOnlyMods : Std.HashSet Lean.Name

private inductive WorkerBinding where
  | oneShot
  | unbound
  | bound (state : BoundWorkerState)

private def envTotalBytes (env : Lean.Environment) : Nat :=
  env.header.regions.foldl (init := 0) fun acc region => acc + region.size.toNat

private def envPrivateBytes (env : Lean.Environment) : Nat :=
  env.header.regions.foldl (init := 0) fun acc region =>
    if region.isMemoryMapped then acc else acc + region.size.toNat

private def matchesPrefix (level : Lean.OLeanLevel) (imports : Array Lean.Import)
    (arts : Lean.NameMap Lean.ImportArtifacts) (entry : PrefixCacheEntry) : Bool :=
  if entry.level != level then
    false
  else if hLe : entry.imports.size <= imports.size then
    let importsOk := Id.run do
      for h : i in [:entry.imports.size] do
        if imports[i]'(Nat.lt_of_lt_of_le h.upper hLe) != entry.imports[i] then
          return false
      return true
    importsOk &&
      entry.artChecks.all fun (modName, expected?) =>
        (arts.find? modName |>.map (·.toArrays)) == expected?
  else
    false

private def findBestPrefix (prefixes : Array PrefixCacheEntry) (level : Lean.OLeanLevel)
    (imports : Array Lean.Import) (arts : Lean.NameMap Lean.ImportArtifacts) :
    Option PrefixCacheEntry := Id.run do
  let mut best? : Option PrefixCacheEntry := none
  for entry in prefixes do
    let better := match best? with
      | none => true
      | some b => entry.imports.size > b.imports.size
    if better && matchesPrefix level imports arts entry then
      best? := some entry
  return best?

private def maxDeepCachedPrefixes : Nat := 6

private def insertPrefixEntries (existing newEntries : Array PrefixCacheEntry) :
    Array PrefixCacheEntry := Id.run do
  if newEntries.isEmpty then
    return existing
  let mut roots : Array PrefixCacheEntry := #[]
  let mut deeps : Array PrefixCacheEntry := #[]
  for e in existing do
    if e.imports.size <= 2 then
      roots := roots.push e
    else
      deeps := deeps.push e
  for ne in newEntries do
    if ne.imports.size <= 2 then
      let replaced := roots.any fun r => r.level == ne.level && r.imports == ne.imports
      if !replaced then
        roots := roots.push ne
    else
      deeps := deeps.filter fun d => !(d.level == ne.level && d.imports == ne.imports)
      deeps := deeps.push ne
      if deeps.size > maxDeepCachedPrefixes then
        deeps := deeps.extract (deeps.size - maxDeepCachedPrefixes) deeps.size
  return roots ++ deeps

private def mkPrefixEntry (level : Lean.OLeanLevel) (prefixImports : Array Lean.Import)
    (state : Lean.ImportState) (env : Lean.Environment)
    (arts : Lean.NameMap Lean.ImportArtifacts) : PrefixCacheEntry := {
  level
  imports := prefixImports
  state
  artChecks := env.header.modules.map fun m =>
    (m.module, arts.find? m.module |>.map (·.toArrays))
  privateBytes := envPrivateBytes env
  totalBytes := envTotalBytes env
}

private def hasRuntimeToComptimeUpgrade (isModule inServer : Bool) (env : Lean.Environment)
    (runtimeOnlyMods : Std.HashSet Lean.Name) : Bool :=
  if runtimeOnlyMods.isEmpty then
    false
  else
    let initModIdxs := Lean.getRegularInitAttrModIdxs env
    initModIdxs.any fun modIdx =>
      if h : modIdx < env.header.modules.size then
        let m := env.header.modules[modIdx]
        let needsRuntimeInit := !isModule || inServer || m.irPhases != .runtime
        needsRuntimeInit && runtimeOnlyMods.contains m.module
      else
        false

private def recordRuntimeOnlyMods (isModule inServer : Bool) (env : Lean.Environment)
    (runtimeOnlyMods : Std.HashSet Lean.Name) : Std.HashSet Lean.Name :=
  if !isModule || inServer then
    runtimeOnlyMods
  else
    env.header.modules.foldl (init := runtimeOnlyMods) fun acc m =>
      if m.irPhases == .runtime then acc.insert m.module else acc

private def normalizePrefixLens (lens : Array Nat) (minExclusive maxExclusive : Nat) : Array Nat := Id.run do
  let sorted := (lens.filter fun k => minExclusive < k && k < maxExclusive).qsort (· < ·)
  let mut out : Array Nat := #[]
  for k in sorted do
    if out.back? != some k then
      out := out.push k
  return out

private inductive ImportCacheResult where
  | loaded (env : Lean.Environment) (prefixes : Array PrefixCacheEntry)
      (deltaPrivateBytes deltaTotalBytes : Nat)
  | retryFresh

private def importWithPrefixCache (imports : Array Lean.Import) (isModule : Bool)
    (opts : Lean.Options) (plugins : Array Lean.Plugin)
    (arts : Lean.NameMap Lean.ImportArtifacts) (prefixes : Array PrefixCacheEntry)
    (cachePrefixLens : Array Nat) (allowCaching : Bool)
    (runtimeOnlyMods : Std.HashSet Lean.Name) :
    IO ImportCacheResult := do
  for imp in imports do
    if imp.module matches .anonymous then
      throw <| IO.userError "import failed, trying to import module with anonymous name"
  let inServer := Lean.Elab.inServer.get opts
  let level : Lean.OLeanLevel :=
    if isModule then
      if inServer then .server else .exported
    else
      .private
  let best? := if allowCaching then findBestPrefix prefixes level imports arts else none
  let initIdx := best?.map (·.imports.size) |>.getD 0
  let initState : Lean.ImportState := best?.map (·.state) |>.getD default
  let basePrivateBytes := best?.map (·.privateBytes) |>.getD 0
  let baseTotalBytes := best?.map (·.totalBytes) |>.getD 0
  let stepLens :=
    if allowCaching then normalizePrefixLens cachePrefixLens initIdx imports.size
    else #[]
  enableInitializers
  Lean.withImporting do
    plugins.forM fun { path, initFn? } => Lean.loadPlugin path initFn?
    let mut curIdx := initIdx
    let mut curState := initState
    let mut newEntries : Array PrefixCacheEntry := #[]
    for k in stepLens do
      let slice := imports.extract curIdx k
      let (_, sNext) ← (Lean.importModulesCore (globalLevel := level) slice arts).run curState
      let prefImports := imports.extract 0 k
      let prefEnv ← Lean.finalizeImport (leakEnv := false) (loadExts := false) (level := level)
        sNext prefImports opts 0
      newEntries := newEntries.push (mkPrefixEntry level prefImports sNext prefEnv arts)
      curState := sNext
      curIdx := k
    let sFinal ←
      if curIdx < imports.size then
        let (_, s) ←
          (Lean.importModulesCore (globalLevel := level) (imports.extract curIdx imports.size) arts).run curState
        pure s
      else
        pure curState
    if !runtimeOnlyMods.isEmpty then
      let preEnv ← Lean.finalizeImport (leakEnv := false) (loadExts := false) (level := level)
        sFinal imports opts 0
      if hasRuntimeToComptimeUpgrade isModule inServer preEnv runtimeOnlyMods then
        return .retryFresh
    let env ← Lean.finalizeImport (leakEnv := false) (loadExts := true) (level := level)
      sFinal imports opts 0
    if allowCaching && cachePrefixLens.contains imports.size && curIdx < imports.size then
      newEntries := newEntries.push (mkPrefixEntry level imports sFinal env arts)
    let totalPrivBytes := envPrivateBytes env
    let deltaPrivBytes := totalPrivBytes - basePrivateBytes
    let deltaTotalBytes := envTotalBytes env - baseTotalBytes
    return .loaded env (insertPrefixEntries prefixes newEntries) deltaPrivBytes deltaTotalBytes

private structure LoadBaseResult where
  env : Lean.Environment
  headerMsgs : Lean.MessageLog
  nextBinding : WorkerBinding
  deltaPrivateBytes : Nat
  deltaTotalBytes : Nat
  reusedEnv : Bool
  retryFresh : Bool

private def loadBaseEnv (req : WorkerRequest) (inputCtx : Lean.Parser.InputContext)
    (headerPos : String.Pos.Raw) (headerMsgs : Lean.MessageLog)
    (imports : Array Lean.Import) (isModule : Bool) (opts : Lean.Options)
    (filteredPlugins : Array Lean.Plugin) (cacheKey : HeaderCacheKey)
    (cachePrefixLens : Array Nat) (binding : WorkerBinding) :
    IO LoadBaseResult := do
  let inServer := Lean.Elab.inServer.get opts
  match binding with
  | .bound st =>
    if st.procKey != cacheKey.procKey then
      throw <| IO.userError s!"worker process is bound to a different runtime environment; refusing to reuse worker for {req.relPath}"
    if st.lastKey == cacheKey then
      return {
        env := st.lastEnv
        headerMsgs
        nextBinding := .bound st
        deltaPrivateBytes := 0
        deltaTotalBytes := 0
        reusedEnv := true
        retryFresh := false
      }
    let boundProcKey := st.procKey
    let prefixes := st.prefixes
    let runtimeOnlyMods := st.runtimeOnlyMods
    try
      match ← importWithPrefixCache imports isModule opts #[] req.setup.importArts prefixes
          cachePrefixLens true runtimeOnlyMods with
      | .retryFresh =>
        let emptyEnv ← Lean.mkEmptyEnvironment
        return {
          env := emptyEnv
          headerMsgs
          nextBinding := .unbound
          deltaPrivateBytes := 0
          deltaTotalBytes := 0
          reusedEnv := false
          retryFresh := true
        }
      | .loaded nextEnv nextPrefixes deltaPrivBytes deltaTotalBytes =>
        let nextRuntimeOnly := recordRuntimeOnlyMods isModule inServer nextEnv runtimeOnlyMods
        let nextState : BoundWorkerState := {
          procKey := boundProcKey
          lastKey := cacheKey
          lastEnv := nextEnv
          prefixes := nextPrefixes
          runtimeOnlyMods := nextRuntimeOnly
        }
        return {
          env := nextEnv
          headerMsgs
          nextBinding := .bound nextState
          deltaPrivateBytes := deltaPrivBytes
          deltaTotalBytes
          reusedEnv := false
          retryFresh := false
        }
    catch e =>
      let emptyEnv ← Lean.mkEmptyEnvironment
      let pos := inputCtx.fileMap.toPosition headerPos
      let msgs := headerMsgs.add { fileName := inputCtx.fileName, data := toString e, pos }
      return {
        env := emptyEnv
        headerMsgs := msgs
        nextBinding := .unbound
        deltaPrivateBytes := 0
        deltaTotalBytes := 0
        reusedEnv := false
        retryFresh := false
      }
  | .unbound | .oneShot =>
    let isLoop := match binding with
      | .unbound => true
      | _ => false
    let sysroot ←
      if req.leanSysroot != "" then pure (System.FilePath.mk req.leanSysroot)
      else Lean.findSysroot
    Lean.initSearchPath sysroot (System.SearchPath.parse req.leanPath)
    let mut loadedDynlibs : Std.HashSet String := {}
    for dynlib in req.setup.dynlibs do
      let key := dynlib.toString
      unless loadedDynlibs.contains key do
        Lean.loadDynlib dynlib
        loadedDynlibs := loadedDynlibs.insert key
    try
      match ← importWithPrefixCache imports isModule opts filteredPlugins req.setup.importArts #[]
          cachePrefixLens isLoop {} with
      | .retryFresh =>
        throw <| IO.userError "internal error: unexpected fresh retry on unbound worker"
      | .loaded env nextPrefixes deltaPrivBytes deltaTotalBytes =>
        let nextBinding :=
          if isLoop then
            .bound {
              procKey := cacheKey.procKey
              lastKey := cacheKey
              lastEnv := env
              prefixes := nextPrefixes
              runtimeOnlyMods := recordRuntimeOnlyMods isModule inServer env {}
            }
          else
            .oneShot
        return {
          env
          headerMsgs
          nextBinding
          deltaPrivateBytes := deltaPrivBytes
          deltaTotalBytes
          reusedEnv := false
          retryFresh := false
        }
    catch e =>
      let env ← Lean.mkEmptyEnvironment
      let pos := inputCtx.fileMap.toPosition headerPos
      let msgs := headerMsgs.add { fileName := inputCtx.fileName, data := toString e, pos }
      return {
        env
        headerMsgs := msgs
        nextBinding := .unbound
        deltaPrivateBytes := 0
        deltaTotalBytes := 0
        reusedEnv := false
        retryFresh := false
      }

private def resolveWorkerFile (rawAbs : String) : IO System.FilePath := do
  let rawPath := System.FilePath.mk rawAbs
  match ← (IO.FS.realPath rawPath).toBaseIO with
  | .ok real =>
    if (← real.pathExists) then
      pure real.normalize
    else
      pure rawPath
  | .error _ =>
    pure rawPath

private structure AnalyzeOutcome where
  comments : Array Core.Comment
  nextBinding : WorkerBinding
  deltaPrivateBytes : Nat
  deltaTotalBytes : Nat
  reusedEnv : Bool
  retryFresh : Bool

private def analyzeTargetWithState
    (prepareEnv : WorkerRequest → System.FilePath → Lean.Name → Lean.Environment → Lean.Environment)
    (req : WorkerRequest) (cachePrefixLens : Array Nat) (binding : WorkerBinding) :
    IO AnalyzeOutcome := do
  let resolvedFile ← resolveWorkerFile req.absFile
  let content ← IO.FS.readFile resolvedFile
  let inputCtx := Lean.Parser.mkInputContext content resolvedFile.toString
  let (headerStx, headerParserState, headerMsgs) ← Lean.Parser.parseHeader inputCtx
  if headerMsgs.hasErrors then
    let errText ← formatErrors inputCtx.fileName req.absFile req.relPath headerMsgs
    throw <| IO.userError s!"parse error in header of {req.relPath}:\n{errText}"
  let opts := applyWorkerOptionOverrides req.setup.options.toOptions
  let headerSyntax : Lean.Elab.HeaderSyntax := ⟨headerStx⟩
  let imports := req.setup.imports?.getD (headerSyntax.imports (includeInit := true))
  let isModule := headerSyntax.isModule || req.setup.isModule
  let mainModule :=
    if req.setup.name == .anonymous then Lean.Name.mkSimple req.relPath
    else req.setup.name
  let filteredPlugins :=
    if req.stripLakePlugin then req.setup.plugins.filter (!isLakeSharedPlugin ·)
    else req.setup.plugins
  let procKey : ProcessRuntimeKey := {
    leanSysroot := req.leanSysroot
    leanPath := req.leanPath
    dynlibs := req.setup.dynlibs.map (·.toString)
    plugins := filteredPlugins.map fun p => (p.path.toString, p.initFn?)
  }
  let cacheKey : HeaderCacheKey := {
    procKey
    isModule
    inServer := Lean.Elab.inServer.get opts
    imports
    optionsJson := (leanOptionsToJson req.setup.options).compress
    importArtsJson := (nameMapToJson req.setup.importArts).compress
  }
  let loaded ←
    loadBaseEnv req inputCtx headerParserState.pos headerMsgs imports isModule opts
      filteredPlugins cacheKey cachePrefixLens binding
  if loaded.retryFresh then
    return {
      comments := #[]
      nextBinding := .unbound
      deltaPrivateBytes := 0
      deltaTotalBytes := 0
      reusedEnv := false
      retryFresh := true
    }
  let baseEnv := loaded.env
  let env := baseEnv.setMainModule mainModule |>.setModulePackage req.setup.package?
  let hdrMsgs := Lean.Elab.checkDeprecatedImports env imports opts inputCtx headerParserState.pos
    loaded.headerMsgs (some headerSyntax) (some headerSyntax)
  let hdrMsgs := Lean.Elab.checkModuleNamePortability mainModule inputCtx headerParserState.pos hdrMsgs
  if hdrMsgs.hasErrors then
    let errText ← formatErrors inputCtx.fileName req.absFile req.relPath hdrMsgs
    throw <| IO.userError s!"import/header elaboration error in {req.relPath}:\n{errText}"
  let env := prepareEnv req resolvedFile mainModule env
  let env := installIncludeStrRelDiag inputCtx.fileName req.relPath env
  let cmdState := Lean.Elab.Command.mkState env hdrMsgs opts
  let hdrCtx := mkParserCtx inputCtx cmdState
  let initialRange : Core.CommandRange := {
    ctx := hdrCtx
    prevPos := 0
    nextPos := headerParserState.pos
    stx := headerStx
  }
  let initFrontendState : Lean.Elab.Frontend.State := {
    commandState := cmdState
    parserState := headerParserState
    cmdPos := headerParserState.pos
  }
  let ((cmdRanges, cmdErrMsgs), finalState) ←
    ((collectFrontendCommands inputCtx #[initialRange] {}).run { inputCtx }).run initFrontendState
  if cmdErrMsgs.hasErrors then
    let errText ← formatErrors inputCtx.fileName req.absFile req.relPath cmdErrMsgs
    throw <| IO.userError s!"elaboration error in {req.relPath}:\n{errText}"
  let finalPos := finalState.parserState.pos
  let allRanges :=
    if finalPos < inputCtx.endPos then
      cmdRanges.push {
        ctx := mkParserCtx inputCtx finalState.commandState
        prevPos := finalPos
        nextPos := inputCtx.endPos
        stx := .missing
      }
    else
      cmdRanges
  match Core.collectRanges allRanges.toList {} with
  | .error e => throw <| IO.userError s!"comment audit error in {req.relPath}: {e}"
  | .ok acc =>
    return {
      comments := Core.sourceOrder acc
      nextBinding := loaded.nextBinding
      deltaPrivateBytes := loaded.deltaPrivateBytes
      deltaTotalBytes := loaded.deltaTotalBytes
      reusedEnv := loaded.reusedEnv
      retryFresh := false
    }

def analyzeTarget (req : WorkerRequest)
    (prepareEnv : WorkerRequest → System.FilePath → Lean.Name → Lean.Environment → Lean.Environment :=
      fun _ _ _ env => env) :
    IO (Array Core.Comment) := do
  let outcome ← analyzeTargetWithState prepareEnv req #[] .oneShot
  return outcome.comments

def runWorkerMode
    (prepareEnv : WorkerRequest → System.FilePath → Lean.Name → Lean.Environment → Lean.Environment :=
      fun _ _ _ env => env) :
    IO Unit := do
  let stdin ← IO.getStdin
  let raw ← stdin.readToEnd
  let req : WorkerRequest ← match Lean.Json.parse raw >>= Lean.fromJson? with
    | .ok r => pure r
    | .error e => throw <| IO.userError s!"invalid worker request JSON: {e}"
  let comments ← analyzeTarget req prepareEnv
  for c in comments do
    IO.println s!"{c.fingerprint} {c.kind} {c.startLine} {c.endLine}"

private def toWireComments (comments : Array Core.Comment) : Array WireComment :=
  comments.map fun c => {
    kind := c.kind
    startLine := c.startLine
    endLine := c.endLine
    fingerprint := c.fingerprint
  }

private def nullStream : IO.FS.Stream := {
  flush := pure ()
  read := fun _ => pure ByteArray.empty
  write := fun _ => pure ()
  getLine := pure ""
  putStr := fun _ => pure ()
  isTty := pure false
}

private def mkCaptureStream (bufRef : IO.Ref ByteArray) : IO.FS.Stream := {
  flush := pure ()
  read := fun _ => pure ByteArray.empty
  write := fun bytes => bufRef.modify (· ++ bytes)
  getLine := pure ""
  putStr := fun s => bufRef.modify (· ++ s.toUTF8)
  isTty := pure false
}

def runWorkerLoopMode
    (prepareEnv : WorkerRequest → System.FilePath → Lean.Name → Lean.Environment → Lean.Environment :=
      fun _ _ _ env => env) :
    IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let initCwd ← IO.Process.getCurrentDir
  let mut binding : WorkerBinding := .unbound
  let mut keepGoing := true
  while keepGoing do
    let rawLine ← stdin.getLine
    if rawLine.isEmpty then
      keepGoing := false
    else
      let line := rawLine.trimAscii.toString
      match Lean.Json.parse line >>= Lean.fromJson? (α := LoopRequest) with
      | .error e =>
        let resp : LoopResponse := {
          reqId := 0
          relPath := ""
          ok := false
          error? := some s!"invalid worker request JSON: {e}"
        }
        stdout.putStrLn (Lean.toJson resp).compress
        stdout.flush
        keepGoing := false
      | .ok lreq =>
        IO.setNumHeartbeats 0
        let capturedOutRef ← IO.mkRef ByteArray.empty
        let captureOut := mkCaptureStream capturedOutRef
        let prevBinding := binding
        binding := .unbound
        let runRes ← (try
          IO.withStdin nullStream <| IO.withStdout captureOut <|
            analyzeTargetWithState prepareEnv lreq.request lreq.cachePrefixLens prevBinding
        finally
          IO.Process.setCurrentDir initCwd).toBaseIO
        match runRes with
        | .ok outcome =>
          if outcome.retryFresh then
            let resp : LoopResponse := {
              reqId := lreq.reqId
              relPath := lreq.request.relPath
              ok := true
              retryFresh := true
            }
            stdout.putStrLn (Lean.toJson resp).compress
            stdout.flush
            keepGoing := false
          else
            let capturedOut ← capturedOutRef.get
            if !capturedOut.isEmpty then
              let preview := match String.fromUTF8? capturedOut with
                | some s =>
                  let trimmed := s.trimAscii.toString
                  if trimmed.isEmpty then s!"<{capturedOut.size} whitespace byte(s)>" else trimmed
                | none => s!"<{capturedOut.size} non-UTF-8 byte(s)>"
              let resp : LoopResponse := {
                reqId := lreq.reqId
                relPath := lreq.request.relPath
                ok := false
                error? := some s!"unexpected stdout output while analyzing {lreq.request.relPath}: {preview}"
              }
              stdout.putStrLn (Lean.toJson resp).compress
              stdout.flush
              keepGoing := false
            else
              binding := outcome.nextBinding
              let resp : LoopResponse := {
                reqId := lreq.reqId
                relPath := lreq.request.relPath
                ok := true
                comments := toWireComments outcome.comments
                envPrivateBytes := outcome.deltaPrivateBytes
                envDeltaTotalBytes := outcome.deltaTotalBytes
                reusedEnv := outcome.reusedEnv
                retryFresh := false
              }
              stdout.putStrLn (Lean.toJson resp).compress
              stdout.flush
        | .error err =>
          let resp : LoopResponse := {
            reqId := lreq.reqId
            relPath := lreq.request.relPath
            ok := false
            error? := some (toString err)
          }
          stdout.putStrLn (Lean.toJson resp).compress
          stdout.flush
          keepGoing := false

end NoComments.Runner
