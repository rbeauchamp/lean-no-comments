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
  fastPath : Bool := false
  reducedImports? : Option (Array Lean.Import) := none
  droppedNamespaces : Array Lean.Name := #[]
  deriving Inhabited

instance : Lean.ToJson LoopRequest where
  toJson r :=
    let base : List (String × Lean.Json) := [
      ("reqId", Lean.toJson r.reqId),
      ("request", Lean.toJson r.request),
      ("cachePrefixLens", Lean.toJson r.cachePrefixLens),
      ("fastPath", Lean.toJson r.fastPath),
      ("droppedNamespaces", Lean.Json.arr (r.droppedNamespaces.map nameToJson))
    ]
    let withReduced := match r.reducedImports? with
      | some imps => ("reducedImports", Lean.Json.arr (imps.map importToJson)) :: base
      | none => base
    Lean.Json.mkObj withReduced

instance : Lean.FromJson LoopRequest where
  fromJson? j := do
    let reqId ← j.getObjValAs? Nat "reqId"
    let request ← j.getObjValAs? WorkerRequest "request"
    let cachePrefixLens ← getObjOptField j "cachePrefixLens" #[]
    let fastPath ← getObjOptField j "fastPath" false
    let reducedImports? ← match ← getOptionalField j "reducedImports" with
      | none => pure none
      | some v =>
        let arr ← v.getArr?
        some <$> arr.mapM importFromJson?
    let droppedNamespaces ← match ← getOptionalField j "droppedNamespaces" with
      | none => pure #[]
      | some v =>
        let arr ← v.getArr?
        arr.mapM nameFromJson?
    return { reqId, request, cachePrefixLens, fastPath, reducedImports?, droppedNamespaces }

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
  fallbackFull : Bool := false
  deriving Inhabited, Lean.ToJson, Lean.FromJson

structure OLeanScanTarget where
  idx : Nat
  isModule : Bool
  inServer : Bool
  imports : Array Lean.Import
  deriving Inhabited

instance : Lean.ToJson OLeanScanTarget where
  toJson t :=
    Lean.Json.mkObj [
      ("idx", Lean.toJson t.idx),
      ("isModule", Lean.toJson t.isModule),
      ("inServer", Lean.toJson t.inServer),
      ("imports", Lean.Json.arr (t.imports.map importToJson))
    ]

instance : Lean.FromJson OLeanScanTarget where
  fromJson? j := do
    let idx ← j.getObjValAs? Nat "idx"
    let isModule ← j.getObjValAs? Bool "isModule"
    let inServer ← j.getObjValAs? Bool "inServer"
    let impsJson ← j.getObjVal? "imports"
    let impsArr ← impsJson.getArr?
    let imports ← impsArr.mapM importFromJson?
    return { idx, isModule, inServer, imports }

structure OLeanScanRequest where
  leanSysroot : String
  leanPath : String
  importArts : Lean.NameMap Lean.ImportArtifacts
  opaqueModules : Array Lean.Name := #[]
  targets : Array OLeanScanTarget
  deriving Inhabited

instance : Lean.ToJson OLeanScanRequest where
  toJson r :=
    Lean.Json.mkObj [
      ("leanSysroot", Lean.toJson r.leanSysroot),
      ("leanPath", Lean.toJson r.leanPath),
      ("importArts", nameMapToJson r.importArts),
      ("opaqueModules", Lean.Json.arr (r.opaqueModules.map nameToJson)),
      ("targets", Lean.toJson r.targets)
    ]

instance : Lean.FromJson OLeanScanRequest where
  fromJson? j := do
    let leanSysroot ← j.getObjValAs? String "leanSysroot"
    let leanPath ← j.getObjValAs? String "leanPath"
    let importArts ← j.getObjVal? "importArts" >>= nameMapFromJson?
    let opaqueModules ← match ← getOptionalField j "opaqueModules" with
      | none => pure #[]
      | some v =>
        let arr ← v.getArr?
        arr.mapM nameFromJson?
    let targets ← j.getObjValAs? (Array OLeanScanTarget) "targets"
    return { leanSysroot, leanPath, importArts, opaqueModules, targets }

structure OLeanScanTargetResult where
  idx : Nat
  reducedImports? : Option (Array Lean.Import) := none
  droppedNamespaceIds : Array Nat := #[]
  deriving Inhabited

instance : Lean.ToJson OLeanScanTargetResult where
  toJson r :=
    let base : List (String × Lean.Json) := [
      ("idx", Lean.toJson r.idx),
      ("droppedNamespaceIds", Lean.toJson r.droppedNamespaceIds)
    ]
    let withImps := match r.reducedImports? with
      | some imps => ("reducedImports", Lean.Json.arr (imps.map importToJson)) :: base
      | none => base
    Lean.Json.mkObj withImps

instance : Lean.FromJson OLeanScanTargetResult where
  fromJson? j := do
    let idx ← j.getObjValAs? Nat "idx"
    let reducedImports? ← match ← getOptionalField j "reducedImports" with
      | none => pure none
      | some v =>
        let arr ← v.getArr?
        some <$> arr.mapM importFromJson?
    let droppedNamespaceIds ← getObjOptField j "droppedNamespaceIds" #[]
    return { idx, reducedImports?, droppedNamespaceIds }

structure OLeanScanResponse where
  namespaces : Array Lean.Name := #[]
  results : Array OLeanScanTargetResult := #[]
  deriving Inhabited

instance : Lean.ToJson OLeanScanResponse where
  toJson r :=
    Lean.Json.mkObj [
      ("namespaces", Lean.Json.arr (r.namespaces.map nameToJson)),
      ("results", Lean.toJson r.results)
    ]

instance : Lean.FromJson OLeanScanResponse where
  fromJson? j := do
    let nsArr ← (← j.getObjVal? "namespaces").getArr?
    let namespaces ← nsArr.mapM nameFromJson?
    let results ← j.getObjValAs? (Array OLeanScanTargetResult) "results"
    return { namespaces, results }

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

private def insertNamePrefixes (acc : Std.HashSet Lean.Name) (n : Lean.Name) :
    Std.HashSet Lean.Name :=
  match n with
  | .anonymous => acc
  | .str p _ => insertNamePrefixes (acc.insert n) p
  | .num p _ => insertNamePrefixes (acc.insert n) p

private def insertScopedExtPrefixes {α β σ : Type} [Inhabited σ]
    (ext : Lean.ScopedEnvExtension α β σ) (env : Lean.Environment)
    (acc : Std.HashSet Lean.Name) : Std.HashSet Lean.Name :=
  let stack := ext.ext.getState env
  stack.scopedEntries.map.fold (init := acc) fun acc ns _ =>
    insertNamePrefixes acc ns

private def buildScopedPrefixes (env : Lean.Environment)
    (simprocExts : List Lean.Meta.Simp.SimprocExtension) : Std.HashSet Lean.Name :=
  let acc := insertScopedExtPrefixes Lean.Parser.parserExtension env {}
  let acc := insertScopedExtPrefixes Lean.Elab.macroAttribute.ext env acc
  let acc := insertScopedExtPrefixes Lean.Elab.Command.commandElabAttribute.ext env acc
  let acc := insertScopedExtPrefixes Lean.Elab.Command.inductiveElabAttr.ext env acc
  let acc := insertScopedExtPrefixes Lean.Elab.Term.termElabAttribute.ext env acc
  let acc := insertScopedExtPrefixes Lean.Elab.Do.doElemElabAttribute.ext env acc
  let acc := insertScopedExtPrefixes Lean.Elab.Do.controlInfoElemAttribute.ext env acc
  let acc := insertScopedExtPrefixes Lean.Elab.Term.Quotation.precheckAttribute.ext env acc
  let acc := insertScopedExtPrefixes Lean.Elab.Tactic.tacticElabAttribute.ext env acc
  let acc := insertScopedExtPrefixes Lean.Elab.Tactic.Grind.grindTacElabAttribute.ext env acc
  let acc := insertScopedExtPrefixes Lean.Elab.Tactic.Try.tryTacticElabAttribute.ext env acc
  let acc := insertScopedExtPrefixes Lean.Elab.Tactic.Grind.symSimprocElabAttribute.ext env acc
  let acc := insertScopedExtPrefixes Lean.Elab.Tactic.Grind.symDischargerElabAttribute.ext env acc
  let acc := insertScopedExtPrefixes Lean.Elab.Tactic.Grind.symDSimprocElabAttribute.ext env acc
  let acc := insertScopedExtPrefixes Lean.Elab.Tactic.Try.trySuggestionExtension env acc
  let acc := insertScopedExtPrefixes Lean.Meta.Tactic.Cbv.cbvSimprocExtension env acc
  let acc := insertScopedExtPrefixes Lean.Elab.Tactic.VCGen.frameProcExt env acc
  simprocExts.foldl (init := acc) fun acc ext => insertScopedExtPrefixes ext env acc

private def onlyLeanElabBuiltinEntry {γ : Type}
    (e : Lean.KeyedDeclsAttribute.AttributeEntry γ) : Bool :=
  e.isBuiltin && (`Lean.Elab).isPrefixOf e.declName

private def onlyLeanElabBuiltinEntries {γ : Type}
    (entries : List (Lean.KeyedDeclsAttribute.AttributeEntry γ)) : Bool :=
  entries.all onlyLeanElabBuiltinEntry

private def scopedKeyedAttrUnhooked {γ : Type}
    (attr : Lean.KeyedDeclsAttribute γ) (env : Lean.Environment)
    (checkedSet : Std.HashSet Lean.SyntaxNodeKind) : Bool :=
  let stack := attr.ext.ext.getState env
  stack.scopedEntries.map.fold (init := true) fun ok _ arr =>
    if !ok then false
    else arr.foldl (init := true) fun ok e =>
      ok && (!checkedSet.contains e.key || onlyLeanElabBuiltinEntry e)

private def fastPathCommandsUnhooked (env : Lean.Environment) : Bool :=
  let checkedKinds : Array Lean.SyntaxNodeKind := #[
    ``Lean.Parser.Command.declaration,
    ``Lean.Parser.Command.«in»,
    ``Lean.Parser.Command.«variable»,
    ``Lean.Parser.Command.include,
    ``Lean.Parser.Command.omit,
    ``Lean.Parser.Command.moduleDoc,
    ``Lean.Parser.Command.«open»,
    ``Lean.Parser.Command.«set_option»,
    ``Lean.Parser.Command.«universe»,
    ``Lean.Parser.Command.«namespace»,
    ``Lean.Parser.Command.«section»,
    ``Lean.Parser.Command.«end»,
    ``Lean.Parser.Command.eoi,
    ``Lean.Parser.Command.exit
  ]
  let checkedSet := checkedKinds.foldl (init := ({} : Std.HashSet Lean.SyntaxNodeKind)) (·.insert ·)
  checkedKinds.all (fun k =>
    onlyLeanElabBuiltinEntries (Lean.Elab.macroAttribute.getEntries env k) &&
      onlyLeanElabBuiltinEntries (Lean.Elab.Command.commandElabAttribute.getEntries env k)) &&
    scopedKeyedAttrUnhooked Lean.Elab.macroAttribute env checkedSet &&
    scopedKeyedAttrUnhooked Lean.Elab.Command.commandElabAttribute env checkedSet

private def isCoreModuleName (m : Lean.Name) : Bool :=
  (`Init).isPrefixOf m || (`Std).isPrefixOf m || (`Lean).isPrefixOf m

private def moduleOfName? (env : Lean.Environment) (n : Lean.Name) : Option Lean.Name :=
  env.getModuleIdxFor? n |>.bind fun idx =>
    if h : idx.toNat < env.header.modules.size then
      some env.header.modules[idx.toNat].module
    else
      none

private def isSysrootPath (sysrootLibPrefix : String) (p : System.FilePath) : IO Bool := do
  if sysrootLibPrefix.isEmpty then
    return false
  let norm ← match ← (IO.FS.realPath p).toBaseIO with
    | .ok real => pure real.normalize.toString
    | .error _ => pure p.normalize.toString
  return norm.startsWith sysrootLibPrefix

private def checkSysrootModule (sysrootLibPrefix : String)
    (importArts : Lean.NameMap Lean.ImportArtifacts)
    (cacheRef : IO.Ref (Std.HashMap Lean.Name Bool)) (m : Lean.Name) : IO Bool := do
  if !isCoreModuleName m then
    return false
  if let some b := (← cacheRef.get)[m]? then
    return b
  let res ← match importArts.find? m with
    | some arts =>
      match arts.olean? with
      | some p => isSysrootPath sysrootLibPrefix p
      | none => pure false
    | none =>
      match ← (Lean.findOLean m).toBaseIO with
      | .ok p => isSysrootPath sysrootLibPrefix p
      | .error _ => pure false
  cacheRef.modify (·.insert m res)
  return res

private def isSysrootDeclName (env : Lean.Environment)
    (isSysMod : Lean.Name → IO Bool) (declName : Lean.Name) : IO Bool := do
  match moduleOfName? env declName with
  | some m => isSysMod m
  | none => return false

private def isOpaqueAutoParamConst (ci : Lean.ConstantInfo) : Bool :=
  ci.type.isConstOf ``Lean.Syntax ||
  (ci.type.find? (·.isConstOf ``autoParam)).isSome ||
  match ci.value? with
  | some v => (v.find? (·.isConstOf ``autoParam)).isSome
  | none => false

private def isSysrootMacroEntry (env : Lean.Environment)
    (isSysMod : Lean.Name → IO Bool) {γ : Type}
    (e : Lean.KeyedDeclsAttribute.AttributeEntry γ) : IO Bool := do
  if e.isBuiltin then
    return true
  isSysrootDeclName env isSysMod e.declName

private def isCoreSyntaxKindM (env : Lean.Environment)
    (isSysMod : Lean.Name → IO Bool) (k : Lean.SyntaxNodeKind) : IO Bool := do
  if (Lean.Elab.Term.termElabAttribute.getEntries env k).any (·.isBuiltin) ||
      (Lean.Elab.Tactic.tacticElabAttribute.getEntries env k).any (·.isBuiltin) ||
      (Lean.Elab.Command.inductiveElabAttr.getEntries env k).any (·.isBuiltin) ||
      (Lean.Elab.Do.doElemElabAttribute.getEntries env k).any (·.isBuiltin) ||
      (Lean.Elab.Do.controlInfoElemAttribute.getEntries env k).any (·.isBuiltin) ||
      (Lean.Elab.Tactic.Grind.grindTacElabAttribute.getEntries env k).any (·.isBuiltin) ||
      (Lean.Elab.Tactic.Try.tryTacticElabAttribute.getEntries env k).any (·.isBuiltin) ||
      (Lean.Elab.Tactic.Grind.symSimprocElabAttribute.getEntries env k).any (·.isBuiltin) ||
      (Lean.Elab.Tactic.Grind.symDischargerElabAttribute.getEntries env k).any (·.isBuiltin) ||
      (Lean.Elab.Tactic.Grind.symDSimprocElabAttribute.getEntries env k).any (·.isBuiltin) ||
      (Lean.Elab.Term.Quotation.precheckAttribute.getEntries env k).any (·.isBuiltin) then
    return true
  let macroEntries := Lean.Elab.macroAttribute.getEntries env k
  for e in macroEntries do
    if ← isSysrootMacroEntry env isSysMod e then
      return true
  match moduleOfName? env k with
  | some m => isSysMod m
  | none => return true

private def collectCustomElabAttr {γ : Type} (env : Lean.Environment)
    (isSysMod : Lean.Name → IO Bool)
    (attr : Lean.KeyedDeclsAttribute γ)
    (initKinds : Std.HashSet Lean.SyntaxNodeKind)
    (initScopedHookNs : Std.HashSet Lean.Name)
    (extraCore : Lean.SyntaxNodeKind → Bool := fun _ => false)
    (ignoreCore : Lean.SyntaxNodeKind → Bool := fun _ => false) :
    IO (Std.HashSet Lean.SyntaxNodeKind × Std.HashSet Lean.Name × Bool) := do
  let mut kinds := initKinds
  let mut scopedHookNs := initScopedHookNs
  let mut hasOnCore := false
  let tbl := (attr.ext.getState env).table
  for (k, es) in tbl.toList do
    let mut hasCustom := false
    for e in es do
      if !(← isSysrootMacroEntry env isSysMod e) then
        hasCustom := true
        break
    if hasCustom then
      kinds := kinds.insert k
      if !ignoreCore k && (extraCore k || es.any (·.isBuiltin) || (← isCoreSyntaxKindM env isSysMod k)) then
        hasOnCore := true
  let scopedGroups := (attr.ext.ext.getState env).scopedEntries.map.fold (init := #[])
    fun acc ns arr => acc.push (ns, arr.toArray)
  for (ns, es) in scopedGroups do
    for e in es do
      if !(← isSysrootMacroEntry env isSysMod e) then
        let k := e.key
        kinds := kinds.insert k
        scopedHookNs := scopedHookNs.insert ns
        if !ignoreCore k && (extraCore k || (attr.getEntries env k).any (·.isBuiltin) ||
            (← isCoreSyntaxKindM env isSysMod k)) then
          hasOnCore := true
  return (kinds, scopedHookNs, hasOnCore)

private structure FastPathEnvHooks where
  fastPathSafe : Bool := false
  scopedPrefixes : Std.HashSet Lean.Name := {}
  scopedHookNamespaces : Std.HashSet Lean.Name := {}
  scopedMacroKinds : Std.HashSet Lean.SyntaxNodeKind := {}
  customTermElabKinds : Std.HashSet Lean.SyntaxNodeKind := {}
  customTacticElabKinds : Std.HashSet Lean.SyntaxNodeKind := {}
  customMacroKinds : Std.HashSet Lean.SyntaxNodeKind := {}
  customMacrosOnCoreKinds : Std.HashSet Lean.SyntaxNodeKind := {}
  coreMacroKinds : Std.HashSet Lean.SyntaxNodeKind := {}
  sysrootMacroDecls : Std.HashSet Lean.Name := {}
  hasCustomTacticOnCoreKind : Bool := false
  deriving Inhabited

private def buildFastPathEnvHooks (env : Lean.Environment) (hasCustomPlugins : Bool)
    (sysroot : System.FilePath) (importArts : Lean.NameMap Lean.ImportArtifacts) :
    IO FastPathEnvHooks := do
  if hasCustomPlugins || !fastPathCommandsUnhooked env then
    return { fastPathSafe := false }
  let sysrootLibDir := sysroot / "lib" / "lean"
  let sysrootLibPrefix ← match ← (IO.FS.realPath sysrootLibDir).toBaseIO with
    | .ok real => pure (real.normalize.toString ++ System.FilePath.pathSeparator.toString)
    | .error _ => pure (sysrootLibDir.normalize.toString ++ System.FilePath.pathSeparator.toString)
  let modCacheRef ← IO.mkRef ({} : Std.HashMap Lean.Name Bool)
  let isSysMod := checkSysrootModule sysrootLibPrefix importArts modCacheRef
  let passEntries := (Lean.Compiler.LCNF.passManagerExt.toEnvExtension.getState env).importedEntries
  for h : modIdx in [:passEntries.size] do
    let modEntries := passEntries[modIdx]
    if !modEntries.isEmpty then
      let modIsSys ← if hM : modIdx < env.header.modules.size then
          isSysMod env.header.modules[modIdx].module
        else pure false
      if !modIsSys then
        for declName in modEntries do
          if !(← isSysrootDeclName env isSysMod declName) then
            return { fastPathSafe := false }
  for h : modIdx in [:env.header.modules.size] do
    let modName := env.header.modules[modIdx].module
    if !(← isSysMod modName) then
      if hMd : modIdx < env.header.moduleData.size then
        for ci in env.header.moduleData[modIdx].constants do
          if isOpaqueAutoParamConst ci then
            return { fastPathSafe := false }
  let mut scopedHookNs : Std.HashSet Lean.Name := {}
  let customTerms : Std.HashSet Lean.SyntaxNodeKind :=
    (({} : Std.HashSet Lean.SyntaxNodeKind).insert ``Lean.byElab).insert ``Lean.includeStr
  let (customTerms, scopedHookNs', hasCustomTermOnCore) ← collectCustomElabAttr env isSysMod
    Lean.Elab.Term.termElabAttribute customTerms scopedHookNs
  scopedHookNs := scopedHookNs'
  if hasCustomTermOnCore then
    return { fastPathSafe := false }
  let isIndCore (k : Lean.SyntaxNodeKind) : Bool :=
    k == ``Lean.Parser.Command.«inductive» ||
    k == ``Lean.Parser.Command.«coinductive» ||
    k == ``Lean.Parser.Command.classInductive ||
    k == ``Lean.Parser.Command.«structure»
  let (customTerms, scopedHookNs', hasCustomIndOnCore) ← collectCustomElabAttr env isSysMod
    Lean.Elab.Command.inductiveElabAttr customTerms scopedHookNs (extraCore := isIndCore)
  scopedHookNs := scopedHookNs'
  if hasCustomIndOnCore then
    return { fastPathSafe := false }
  let (customTerms, scopedHookNs', hasCustomDoOnCore) ← collectCustomElabAttr env isSysMod
    Lean.Elab.Do.doElemElabAttribute customTerms scopedHookNs
  scopedHookNs := scopedHookNs'
  if hasCustomDoOnCore then
    return { fastPathSafe := false }
  let (customTerms, scopedHookNs', hasCustomDoCtrlOnCore) ← collectCustomElabAttr env isSysMod
    Lean.Elab.Do.controlInfoElemAttribute customTerms scopedHookNs
  scopedHookNs := scopedHookNs'
  if hasCustomDoCtrlOnCore then
    return { fastPathSafe := false }
  let (customTerms, scopedHookNs', hasCustomPrecheckOnCore) ← collectCustomElabAttr env isSysMod
    Lean.Elab.Term.Quotation.precheckAttribute customTerms scopedHookNs
  scopedHookNs := scopedHookNs'
  if hasCustomPrecheckOnCore then
    return { fastPathSafe := false }
  let customTacs : Std.HashSet Lean.SyntaxNodeKind :=
    ({} : Std.HashSet Lean.SyntaxNodeKind).insert ``Lean.Parser.Tactic.runTac
  let (customTacs, scopedHookNs', tacOnCore) ← collectCustomElabAttr env isSysMod
    Lean.Elab.Tactic.tacticElabAttribute customTacs scopedHookNs
    (ignoreCore := (· == ``Lean.calcTactic))
  scopedHookNs := scopedHookNs'
  if customTacs.contains ``Lean.Parser.Tactic.exact then
    return { fastPathSafe := false }
  let mut hasCustomTacticOnCoreKind := tacOnCore
  let (customTacs, scopedHookNs', hasCustomGrindOnCore) ← collectCustomElabAttr env isSysMod
    Lean.Elab.Tactic.Grind.grindTacElabAttribute customTacs scopedHookNs
  scopedHookNs := scopedHookNs'
  if hasCustomGrindOnCore then
    return { fastPathSafe := false }
  let (customTacs, scopedHookNs', hasCustomTryOnCore) ← collectCustomElabAttr env isSysMod
    Lean.Elab.Tactic.Try.tryTacticElabAttribute customTacs scopedHookNs
  scopedHookNs := scopedHookNs'
  if hasCustomTryOnCore then
    return { fastPathSafe := false }
  let (customTacs, scopedHookNs', hasCustomSymSimpOnCore) ← collectCustomElabAttr env isSysMod
    Lean.Elab.Tactic.Grind.symSimprocElabAttribute customTacs scopedHookNs
  scopedHookNs := scopedHookNs'
  if hasCustomSymSimpOnCore then
    return { fastPathSafe := false }
  let (customTacs, scopedHookNs', hasCustomSymDischOnCore) ← collectCustomElabAttr env isSysMod
    Lean.Elab.Tactic.Grind.symDischargerElabAttribute customTacs scopedHookNs
  scopedHookNs := scopedHookNs'
  if hasCustomSymDischOnCore then
    return { fastPathSafe := false }
  let (customTacs, scopedHookNs', hasCustomSymDSimpOnCore) ← collectCustomElabAttr env isSysMod
    Lean.Elab.Tactic.Grind.symDSimprocElabAttribute customTacs scopedHookNs
  scopedHookNs := scopedHookNs'
  if hasCustomSymDSimpOnCore then
    return { fastPathSafe := false }
  for e in Lean.Elab.Tactic.Try.trySuggestionExtension.getState env do
    if !(← isSysrootDeclName env isSysMod e.name) then
      hasCustomTacticOnCoreKind := true
      break
  let scopedTryGroups := (Lean.Elab.Tactic.Try.trySuggestionExtension.ext.getState env).scopedEntries.map.fold
    (init := #[]) fun acc ns arr => acc.push (ns, arr.toArray)
  for (ns, es) in scopedTryGroups do
    for e in es do
      if !(← isSysrootDeclName env isSysMod e.name) then
        scopedHookNs := scopedHookNs.insert ns
        hasCustomTacticOnCoreKind := true
  let simprocExts := (← Lean.Meta.Simp.simprocExtensionMapRef.get).toList.map (·.2)
  let simpDeclEntries := (Lean.Meta.Simp.simprocDeclExt.toEnvExtension.getState env).importedEntries
  for h : modIdx in [:simpDeclEntries.size] do
    let modEntries := simpDeclEntries[modIdx]
    if !modEntries.isEmpty then
      let modIsSys ← if hM : modIdx < env.header.modules.size then
          isSysMod env.header.modules[modIdx].module
        else pure false
      if !modIsSys then
        for d in modEntries do
          if !(← isSysrootDeclName env isSysMod d.declName) then
            hasCustomTacticOnCoreKind := true
  for spExt in simprocExts do
    let spEntries := (spExt.ext.toEnvExtension.getState env).importedEntries
    for h : modIdx in [:spEntries.size] do
      let modEntries := spEntries[modIdx]
      if !modEntries.isEmpty then
        let modIsSys ← if hM : modIdx < env.header.modules.size then
            isSysMod env.header.modules[modIdx].module
          else pure false
        if !modIsSys then
          for entry in modEntries do
            match entry with
            | .global e =>
              if !(← isSysrootDeclName env isSysMod e.declName) then
                hasCustomTacticOnCoreKind := true
            | .scoped ns e =>
              if !(← isSysrootDeclName env isSysMod e.declName) then
                scopedHookNs := scopedHookNs.insert ns
                hasCustomTacticOnCoreKind := true
  let cbvDeclEntries := (Lean.Meta.Tactic.Cbv.cbvSimprocDeclExt.toEnvExtension.getState env).importedEntries
  for h : modIdx in [:cbvDeclEntries.size] do
    let modEntries := cbvDeclEntries[modIdx]
    if !modEntries.isEmpty then
      let modIsSys ← if hM : modIdx < env.header.modules.size then
          isSysMod env.header.modules[modIdx].module
        else pure false
      if !modIsSys then
        for d in modEntries do
          if !(← isSysrootDeclName env isSysMod d.declName) then
            hasCustomTacticOnCoreKind := true
  let cbvExtEntries := (Lean.Meta.Tactic.Cbv.cbvSimprocExtension.ext.toEnvExtension.getState env).importedEntries
  for h : modIdx in [:cbvExtEntries.size] do
    let modEntries := cbvExtEntries[modIdx]
    if !modEntries.isEmpty then
      let modIsSys ← if hM : modIdx < env.header.modules.size then
          isSysMod env.header.modules[modIdx].module
        else pure false
      if !modIsSys then
        for entry in modEntries do
          match entry with
          | .global e =>
            if !(← isSysrootDeclName env isSysMod e.declName) then
              hasCustomTacticOnCoreKind := true
          | .scoped ns e =>
            if !(← isSysrootDeclName env isSysMod e.declName) then
              scopedHookNs := scopedHookNs.insert ns
              hasCustomTacticOnCoreKind := true
  let frameExtEntries := (Lean.Elab.Tactic.VCGen.frameProcExt.ext.toEnvExtension.getState env).importedEntries
  for h : modIdx in [:frameExtEntries.size] do
    let modEntries := frameExtEntries[modIdx]
    if !modEntries.isEmpty then
      let modIsSys ← if hM : modIdx < env.header.modules.size then
          isSysMod env.header.modules[modIdx].module
        else pure false
      if !modIsSys then
        for entry in modEntries do
          match entry with
          | .global declName =>
            if !(← isSysrootDeclName env isSysMod declName) then
              hasCustomTacticOnCoreKind := true
          | .scoped ns declName =>
            if !(← isSysrootDeclName env isSysMod declName) then
              scopedHookNs := scopedHookNs.insert ns
              hasCustomTacticOnCoreKind := true
  if let some declName := Lean.LibrarySuggestions.librarySuggestionsExt.getState env then
    if !(← isSysrootDeclName env isSysMod declName) then
      hasCustomTacticOnCoreKind := true
  let macroTbl := (Lean.Elab.macroAttribute.ext.getState env).table
  let mut customMacros : Std.HashSet Lean.SyntaxNodeKind := {}
  let mut customMacrosOnCore : Std.HashSet Lean.SyntaxNodeKind := {}
  let mut scopedMacroKinds : Std.HashSet Lean.SyntaxNodeKind := {}
  let mut sysrootMacroDecls : Std.HashSet Lean.Name := {}
  for (k, es) in macroTbl.toList do
    let mut hasNonCore := false
    for e in es do
      if ← isSysrootMacroEntry env isSysMod e then
        sysrootMacroDecls := sysrootMacroDecls.insert e.declName
      else
        hasNonCore := true
    if hasNonCore then
      customMacros := customMacros.insert k
      if ← isCoreSyntaxKindM env isSysMod k then
        customMacrosOnCore := customMacrosOnCore.insert k
  let scopedMacroGroups := (Lean.Elab.macroAttribute.ext.ext.getState env).scopedEntries.map.fold
    (init := #[]) fun acc ns arr => acc.push (ns, arr.toArray)
  for (ns, es) in scopedMacroGroups do
    for e in es do
      let k := e.key
      scopedMacroKinds := scopedMacroKinds.insert k
      if ← isSysrootMacroEntry env isSysMod e then
        sysrootMacroDecls := sysrootMacroDecls.insert e.declName
      else
        scopedHookNs := scopedHookNs.insert ns
        customMacros := customMacros.insert k
        if ← isCoreSyntaxKindM env isSysMod k then
          customMacrosOnCore := customMacrosOnCore.insert k
  if customMacros.contains Lean.identKind ||
      customMacros.contains Lean.choiceKind ||
      customMacros.contains Lean.nullKind ||
      customMacrosOnCore.contains ``Lean.Parser.Term.byTactic ||
      customMacrosOnCore.contains ``Lean.Parser.Tactic.tacticSeq ||
      customMacrosOnCore.contains ``Lean.Parser.Tactic.tacticSeq1Indented ||
      customMacrosOnCore.contains ``Lean.Parser.Tactic.exact then
    return { fastPathSafe := false }
  let mut coreMacros : Std.HashSet Lean.SyntaxNodeKind := {}
  if !customMacrosOnCore.isEmpty || hasCustomTacticOnCoreKind then
    for (k, es) in macroTbl.toList do
      if es.any fun e => e.isBuiltin || sysrootMacroDecls.contains e.declName then
        coreMacros := coreMacros.insert k
    for (_, es) in scopedMacroGroups do
      for e in es do
        if e.isBuiltin || sysrootMacroDecls.contains e.declName then
          coreMacros := coreMacros.insert e.key
  return {
    fastPathSafe := true
    scopedPrefixes := buildScopedPrefixes env simprocExts
    scopedHookNamespaces := scopedHookNs
    scopedMacroKinds
    customTermElabKinds := customTerms
    customTacticElabKinds := customTacs
    customMacroKinds := customMacros
    customMacrosOnCoreKinds := customMacrosOnCore
    coreMacroKinds := coreMacros
    sysrootMacroDecls
    hasCustomTacticOnCoreKind
  }

private def isClosedSyntaxInertSimpleAttrName (n : Lean.Name) : Bool :=
  match n with
  | `expose
  | `no_expose
  | `inline
  | `noinline
  | `always_inline
  | `reducible
  | `irreducible
  | `semireducible
  | `instance_reducible
  | `match_pattern
  | `refl
  | `symm
  | `congr
  | `csimp
  | `deprecated_arg
  | `inherit_doc
  | `implemented_by => true
  | _ => false

private def isClosedSyntaxInertAttr (attrInst : Lean.Syntax) : Bool :=
  if attrInst.getKind != ``Lean.Parser.Term.attrInstance || attrInst.getNumArgs < 2 then
    false
  else
    let attr := attrInst[1]
    let k := attr.getKind
    if k == ``Lean.Parser.Attr.simple then
      attr.getNumArgs >= 1 && attr[0].isIdent &&
        isClosedSyntaxInertSimpleAttrName attr[0].getId.eraseMacroScopes
    else
      k == ``Lean.Parser.Attr.simp ||
      k == ``Lean.Parser.Attr.ext ||
      k == ``Lean.Parser.Attr.grind ||
      k == ``Lean.deprecated ||
      k == ``Lean.Parser.Attr.«class» ||
      k == ``Lean.Parser.Attr.«instance» ||
      k == ``Lean.Parser.Attr.default_instance ||
      k == ``Lean.Parser.Attr.«specialize» ||
      k == ``Lean.Parser.Attr.extern ||
      k == ``Lean.Parser.Attr.«export» ||
      k == ``Lean.Parser.Attr.recursor

private def isBuiltinDerivingClass (canonical : Lean.Name) : Bool :=
  match canonical with
  | `Repr
  | `BEq
  | `DecidableEq
  | `Inhabited
  | ``Hashable
  | `Ord
  | `Nonempty
  | ``ReflBEq
  | ``LawfulBEq
  | `SizeOf
  | ``Lean.ToJson
  | ``Lean.FromJson
  | ``Lean.ToExpr => true
  | _ => false

private def nameHasSuffix (full suffix : Lean.Name) : Bool :=
  match suffix with
  | .anonymous => true
  | .str sp ss =>
    match full with
    | .str fp fs => fs == ss && nameHasSuffix fp sp
    | _ => false
  | .num sp sk =>
    match full with
    | .num fp fk => fk == sk && nameHasSuffix fp sp
    | _ => false

private def hasInstNameComponent : Lean.Name → Bool
  | .anonymous => false
  | .str p s => s.startsWith "inst" || hasInstNameComponent p
  | .num p _ => hasInstNameComponent p

private def hasAncestorPrefix (prefixes : Std.HashSet Lean.Name) : Lean.Name → Bool
  | .anonymous => false
  | n@(.str p _) => prefixes.contains n || hasAncestorPrefix prefixes p
  | n@(.num p _) => prefixes.contains n || hasAncestorPrefix prefixes p

private structure FastLocalState where
  skippedAnyDecl : Bool := false
  localSkippedNs : Std.HashSet Lean.Name := {}
  skippedDeclPrefixes : Std.HashSet Lean.Name := {}
  hasSkippedGeneratedInst : Bool := false
  droppedOpenedIdents : Std.HashSet Lean.Name := {}
  deriving Inhabited

private def isPotentialLocalSkippedNs (localSt : FastLocalState) (cand : Lean.Name) : Bool :=
  localSt.localSkippedNs.contains cand ||
  hasAncestorPrefix localSt.skippedDeclPrefixes cand ||
  (localSt.hasSkippedGeneratedInst && hasInstNameComponent cand)

private def resolveScopeDepth? (isNs : Lean.Name → Bool) (n currNs : Lean.Name) :
    Option (Lean.Name × Nat) :=
  match currNs with
  | .str p _ =>
    if isNs (currNs ++ n) then some (currNs ++ n, currNs.getNumParts)
    else resolveScopeDepth? isNs n p
  | .anonymous =>
    let n' := n.replacePrefix `_root_ .anonymous
    if isNs n' then some (n', 0) else none
  | _ => none

private def resolveNameSetUsingOpenDecls (isNs : Lean.Name → Bool)
    (n : Lean.Name) : List Lean.OpenDecl → List Lean.Name
  | [] => []
  | Lean.OpenDecl.simple ns exs :: ds =>
    if isNs (ns ++ n) && !exs.contains n then
      (ns ++ n) :: resolveNameSetUsingOpenDecls isNs n ds
    else
      resolveNameSetUsingOpenDecls isNs n ds
  | _ :: ds => resolveNameSetUsingOpenDecls isNs n ds

private def resolveFullNamespace (env : Lean.Environment) (dropped : Std.HashSet Lean.Name)
    (currNs : Lean.Name) (openDecls : List Lean.OpenDecl) (id : Lean.Name) : List Lean.Name :=
  let envScope? := resolveScopeDepth? env.isNamespace id currNs
  let dropScope? := resolveScopeDepth? dropped.contains id currNs
  let bestScope? : Option Lean.Name := match envScope?, dropScope? with
    | some (e, de), some (d, dd) => if dd > de then some d else some e
    | some (e, _), none => some e
    | none, some (d, _) => some d
    | none, none => none
  let opens := resolveNameSetUsingOpenDecls (fun n => env.isNamespace n || dropped.contains n)
    id openDecls
  match bestScope? with
  | some s => s :: opens
  | none => opens

private def hitsLocalSkipped (localSt : FastLocalState) (currNs : Lean.Name)
    (openDecls : List Lean.OpenDecl) (id : Lean.Name) : Bool :=
  let isPot := isPotentialLocalSkippedNs localSt
  (resolveScopeDepth? isPot id currNs).isSome ||
  !(resolveNameSetUsingOpenDecls isPot id openDecls).isEmpty

private def isClosedSyntaxInertDerivingClass (clsStx : Lean.Syntax)
    (env : Lean.Environment) (opts : Lean.Options) (currNs : Lean.Name)
    (openDecls : List Lean.OpenDecl) (dropped : Std.HashSet Lean.Name)
    (localSt : FastLocalState) (droppedOpenedIdents : Std.HashSet Lean.Name)
    (handlers : Lean.NameMap (List Lean.Elab.DerivingHandler)) : Bool :=
  if clsStx.getKind != ``Lean.Parser.Command.derivingClass || clsStx.getNumArgs < 2 then
    false
  else if !clsStx[1].isIdent then
    false
  else
    let rawId := clsStx[1].getId.eraseMacroScopes
    if droppedOpenedIdents.contains rawId then
      false
    else if hitsLocalSkipped localSt currNs openDecls rawId then
      false
    else if (resolveScopeDepth? dropped.contains rawId currNs).isSome ||
        !(resolveNameSetUsingOpenDecls dropped.contains rawId openDecls).isEmpty then
      false
    else
      match Lean.ResolveName.resolveGlobalName env opts currNs openDecls clsStx[1].getId with
      | [(canonical, [])] =>
        if !isBuiltinDerivingClass canonical then
          false
        else if (handlers.find? canonical).map (·.length) != some 1 then
          false
        else
          let suffixNoRoot := rawId.replacePrefix `_root_ .anonymous
          handlers.foldl (init := true) fun ok k _ =>
            ok && (k == canonical || !nameHasSuffix k suffixNoRoot)
      | _ => false

private def isClosedSyntaxInertDeclInnerKind (k : Lean.SyntaxNodeKind) : Bool :=
  k == ``Lean.Parser.Command.«abbrev» ||
  k == ``Lean.Parser.Command.definition ||
  k == ``Lean.Parser.Command.«theorem» ||
  k == ``Lean.Parser.Command.«opaque» ||
  k == ``Lean.Parser.Command.«instance» ||
  k == ``Lean.Parser.Command.«axiom» ||
  k == ``Lean.Parser.Command.«example» ||
  k == ``Lean.Parser.Command.«inductive» ||
  k == ``Lean.Parser.Command.«coinductive» ||
  k == ``Lean.Parser.Command.classInductive ||
  k == ``Lean.Parser.Command.«structure»

private def isPlainMarkdownModuleDoc (cmd : Lean.Syntax) : Bool :=
  cmd.getKind == ``Lean.Parser.Command.moduleDoc &&
    cmd.getNumArgs >= 2 &&
    cmd[1].getKind == ``Lean.Parser.Command.commentBody

private def resolveOpenExplicitTarget? (env : Lean.Environment) (opts : Lean.Options)
    (nss : List Lean.Name) (fromId : Lean.Name) : Option Lean.Name := Id.run do
  let mut hits : Array Lean.Name := #[]
  for ns in nss do
    let candidate := ns ++ fromId
    if env.contains candidate then
      hits := hits.push candidate
    else
      match Lean.ResolveName.resolveGlobalName env opts .anonymous [] candidate with
      | [(target, [])] => hits := hits.push target
      | _ => pure ()
  if hits.size == 1 then
    hits[0]?
  else
    none

private def checkOpenDeclInScope (env : Lean.Environment) (opts : Lean.Options)
    (currNs : Lean.Name)
    (parsedOpen trueOpen : List Lean.OpenDecl) (dropped : Std.HashSet Lean.Name)
    (localSt : FastLocalState) (droppedOpened : Std.HashSet Lean.Name)
    (scopedPrefixes scopedHookNamespaces : Std.HashSet Lean.Name) (decl : Lean.Syntax) :
    Option (List Lean.OpenDecl × List Lean.OpenDecl × Std.HashSet Lean.Name) := Id.run do
  let dk := decl.getKind
  let mut curParsed := parsedOpen
  let mut curTrue := trueOpen
  let mut curDroppedOpened := droppedOpened
  if dk == ``Lean.Parser.Command.openSimple then
    if decl.getNumArgs < 1 then return none
    for idStx in decl[0].getArgs do
      if !idStx.isIdent then return none
      let id := idStx.getId.eraseMacroScopes
      if hitsLocalSkipped localSt currNs curTrue id then return none
      let parseRes := Lean.ResolveName.resolveNamespace env currNs curParsed id
      let trueRes := resolveFullNamespace env dropped currNs curTrue id
      if trueRes.isEmpty || trueRes.any scopedHookNamespaces.contains then return none
      if parseRes == trueRes then
        for ns in trueRes do
          curParsed := Lean.OpenDecl.simple ns [] :: curParsed
          curTrue := Lean.OpenDecl.simple ns [] :: curTrue
      else if parseRes.isEmpty && !trueRes.any scopedPrefixes.contains then
        for ns in trueRes do
          curTrue := Lean.OpenDecl.simple ns [] :: curTrue
      else
        return none
    return some (curParsed, curTrue, curDroppedOpened)
  else if dk == ``Lean.Parser.Command.openScoped then
    if decl.getNumArgs < 2 then return none
    for idStx in decl[1].getArgs do
      if !idStx.isIdent then return none
      let id := idStx.getId.eraseMacroScopes
      if hitsLocalSkipped localSt currNs curTrue id then return none
      let parseRes := Lean.ResolveName.resolveNamespace env currNs curParsed id
      let trueRes := resolveFullNamespace env dropped currNs curTrue id
      if trueRes.isEmpty || trueRes.any scopedHookNamespaces.contains then return none
      if parseRes != trueRes && !(parseRes.isEmpty && !trueRes.any scopedPrefixes.contains) then
        return none
    return some (curParsed, curTrue, curDroppedOpened)
  else if dk == ``Lean.Parser.Command.openOnly then
    if decl.getNumArgs < 3 || !decl[0].isIdent then return none
    let id := decl[0].getId.eraseMacroScopes
    if hitsLocalSkipped localSt currNs curTrue id then return none
    let parseRes := Lean.ResolveName.resolveNamespace env currNs curParsed id
    let trueRes := resolveFullNamespace env dropped currNs curTrue id
    if trueRes.isEmpty then return none
    if parseRes != trueRes && !parseRes.isEmpty then return none
    for item in decl[2].getArgs do
      if !item.isIdent then return none
      let itemId := item.getId.eraseMacroScopes
      if parseRes == trueRes then
        match resolveOpenExplicitTarget? env opts trueRes itemId with
        | some target =>
          curParsed := Lean.OpenDecl.explicit itemId target :: curParsed
          curTrue := Lean.OpenDecl.explicit itemId target :: curTrue
        | none => return none
      else
        curDroppedOpened := curDroppedOpened.insert itemId
        for ns in trueRes do
          curTrue := Lean.OpenDecl.explicit itemId (ns ++ itemId) :: curTrue
    return some (curParsed, curTrue, curDroppedOpened)
  else if dk == ``Lean.Parser.Command.openHiding then
    if decl.getNumArgs < 3 || !decl[0].isIdent then return none
    if !decl[2].getArgs.all (·.isIdent) then return none
    let id := decl[0].getId.eraseMacroScopes
    if hitsLocalSkipped localSt currNs curTrue id then return none
    let parseRes := Lean.ResolveName.resolveNamespace env currNs curParsed id
    let trueRes := resolveFullNamespace env dropped currNs curTrue id
    match trueRes with
    | [ns] =>
      if scopedHookNamespaces.contains ns then return none
      if parseRes != trueRes && !(parseRes.isEmpty && !scopedPrefixes.contains ns) then
        return none
      let exs := decl[2].getArgs.map (·.getId.eraseMacroScopes) |>.toList
      if parseRes == trueRes then
        curParsed := Lean.OpenDecl.simple ns exs :: curParsed
      curTrue := Lean.OpenDecl.simple ns exs :: curTrue
      return some (curParsed, curTrue, curDroppedOpened)
    | _ => return none
  else if dk == ``Lean.Parser.Command.openRenaming then
    if decl.getNumArgs < 3 || !decl[0].isIdent then return none
    let id := decl[0].getId.eraseMacroScopes
    if hitsLocalSkipped localSt currNs curTrue id then return none
    let parseRes := Lean.ResolveName.resolveNamespace env currNs curParsed id
    let trueRes := resolveFullNamespace env dropped currNs curTrue id
    match trueRes with
    | [ns] =>
      if parseRes != trueRes && !parseRes.isEmpty then return none
      for item in decl[2].getSepArgs do
        if item.getKind != ``Lean.Parser.Command.openRenamingItem ||
            item.getNumArgs < 3 || !item[0].isIdent || !item[2].isIdent then
          return none
        let fromId := item[0].getId.eraseMacroScopes
        let toId := item[2].getId.eraseMacroScopes
        if parseRes == trueRes then
          match resolveOpenExplicitTarget? env opts [ns] fromId with
          | some target =>
            curParsed := Lean.OpenDecl.explicit toId target :: curParsed
            curTrue := Lean.OpenDecl.explicit toId target :: curTrue
          | none => return none
        else
          curDroppedOpened := curDroppedOpened.insert toId
          curTrue := Lean.OpenDecl.explicit toId (ns ++ fromId) :: curTrue
      return some (curParsed, curTrue, curDroppedOpened)
    | _ => return none
  else
    return none

private def expandMacroEntriesStrict (env : Lean.Environment)
    (sysrootMacroDecls : Std.HashSet Lean.Name)
    (scopedMacroKinds : Std.HashSet Lean.SyntaxNodeKind) (onlyNonCore : Bool)
    (stx : Lean.Syntax) : Lean.MacroM (Option Lean.Syntax) := do
  if scopedMacroKinds.contains stx.getKind then
    throw (Lean.Macro.Exception.error .missing "scoped macro expansion")
  let entries := Lean.Elab.macroAttribute.getEntries env stx.getKind
  let mut nonCoreMatch? : Option Lean.Syntax := none
  for e in entries do
    let isCore := e.isBuiltin || sysrootMacroDecls.contains e.declName
    if !isCore then
      try
        let stx' ← Lean.withFreshMacroScope (e.value stx)
        if nonCoreMatch?.isSome then
          throw (Lean.Macro.Exception.error .missing "ambiguous non-core macro expansion")
        nonCoreMatch? := some stx'
      catch
        | Lean.Macro.Exception.unsupportedSyntax => pure ()
        | ex => throw ex
  if let some stx' := nonCoreMatch? then
    for e in entries do
      if !e.isBuiltin && sysrootMacroDecls.contains e.declName then
        try
          let _ ← Lean.withFreshMacroScope (e.value stx)
          throw (Lean.Macro.Exception.error .missing "ambiguous macro expansion")
        catch
          | Lean.Macro.Exception.unsupportedSyntax => pure ()
          | ex => throw ex
    return some stx'
  if onlyNonCore then
    return none
  for e in entries do
    let isCore := e.isBuiltin || sysrootMacroDecls.contains e.declName
    if isCore then
      try
        let stx' ← Lean.withFreshMacroScope (e.value stx)
        return some stx'
      catch
        | Lean.Macro.Exception.unsupportedSyntax => pure ()
        | ex => throw ex
  return none

private def mkPureMacroCtx (env : Lean.Environment) (opts : Lean.Options)
    (currNs : Lean.Name) (openDecls : List Lean.OpenDecl) (incompleteEnv : Bool)
    (sysrootMacroDecls : Std.HashSet Lean.Name)
    (scopedMacroKinds : Std.HashSet Lean.SyntaxNodeKind) :
    Lean.Macro.Context :=
  let methods := Lean.Macro.mkMethods {
    expandMacro? := expandMacroEntriesStrict env sysrootMacroDecls scopedMacroKinds false
    hasDecl := fun declName => do
      if incompleteEnv then
        throw (Lean.Macro.Exception.error .missing "env-dependent macro")
      let env := env.setExporting false
      return env.contains (Lean.mkPrivateName env declName) ||
        env.contains (Lean.privateToUserName declName)
    getCurrNamespace := return currNs
    resolveNamespace := fun n => do
      if incompleteEnv then
        throw (Lean.Macro.Exception.error .missing "env-dependent macro")
      return Lean.ResolveName.resolveNamespace env currNs openDecls n
    resolveGlobalName := fun n => do
      if incompleteEnv then
        throw (Lean.Macro.Exception.error .missing "env-dependent macro")
      return Lean.ResolveName.resolveGlobalName env opts currNs openDecls n
  }
  {
    methods := methods
    quotContext := `NoComments.FastPath
    currMacroScope := 1
    ref := .missing
  }

private def tryExpandMacrosPure (env : Lean.Environment) (opts : Lean.Options)
    (currNs : Lean.Name) (openDecls : List Lean.OpenDecl) (incompleteEnv : Bool)
    (sysrootMacroDecls : Std.HashSet Lean.Name)
    (scopedMacroKinds : Std.HashSet Lean.SyntaxNodeKind) (onlyNonCore : Bool)
    (stx : Lean.Syntax) : Except Unit (Option Lean.Syntax) :=
  let ctx := mkPureMacroCtx env opts currNs openDecls incompleteEnv sysrootMacroDecls scopedMacroKinds
  let action := expandMacroEntriesStrict env sysrootMacroDecls scopedMacroKinds onlyNonCore stx
  match (action ctx).run default with
  | .ok res _ => .ok res
  | .error Lean.Macro.Exception.unsupportedSyntax _ => .ok none
  | .error (Lean.Macro.Exception.error _ _) _ => .error ()

private def expandDeclValEqnsPure (env : Lean.Environment) (opts : Lean.Options)
    (currNs : Lean.Name) (openDecls : List Lean.OpenDecl) (incompleteEnv : Bool)
    (sysrootMacroDecls : Std.HashSet Lean.Name)
    (scopedMacroKinds : Std.HashSet Lean.SyntaxNodeKind)
    (stx : Lean.Syntax) : Except Unit Lean.Syntax :=
  if stx.getNumArgs < 1 || stx[0].getNumArgs < 3 then
    .error ()
  else
    let ctx := mkPureMacroCtx env opts currNs openDecls incompleteEnv sysrootMacroDecls scopedMacroKinds
    let action : Lean.MacroM Lean.Syntax := do
      let matchStx ← Lean.Elab.Term.expandMatchAltsIntoMatch stx stx[0][0] (useExplicit := true)
      Lean.Elab.Term.expandWhereDeclsOpt stx[0][2] matchStx
    match (action ctx).run default with
    | .ok res _ => .ok res
    | .error _ _ => .error ()

private def expandWhereStructInstPure (env : Lean.Environment) (opts : Lean.Options)
    (currNs : Lean.Name) (openDecls : List Lean.OpenDecl) (incompleteEnv : Bool)
    (sysrootMacroDecls : Std.HashSet Lean.Name)
    (scopedMacroKinds : Std.HashSet Lean.SyntaxNodeKind)
    (stx : Lean.Syntax) : Except Unit Lean.Syntax :=
  let ctx := mkPureMacroCtx env opts currNs openDecls incompleteEnv sysrootMacroDecls scopedMacroKinds
  let action : Lean.MacroM Lean.Syntax := do
    match stx with
    | `(Lean.Parser.Command.whereStructInst| where $[$structInstFields];* $[$whereDecls?:whereDecls]?) =>
      let body ← `(Lean.Parser.Term.structInst| { $structInstFields,* })
      match whereDecls? with
      | some wd => Lean.Elab.Term.expandWhereDecls wd body
      | none => return body
    | _ => Lean.Macro.throwUnsupported
  match (action ctx).run default with
  | .ok res _ => .ok res
  | .error _ _ => .error ()

private def expandDeclValSimpleWherePure (env : Lean.Environment) (opts : Lean.Options)
    (currNs : Lean.Name) (openDecls : List Lean.OpenDecl) (incompleteEnv : Bool)
    (sysrootMacroDecls : Std.HashSet Lean.Name)
    (scopedMacroKinds : Std.HashSet Lean.SyntaxNodeKind)
    (whereDeclsOpt body : Lean.Syntax) : Except Unit Lean.Syntax :=
  let ctx := mkPureMacroCtx env opts currNs openDecls incompleteEnv sysrootMacroDecls scopedMacroKinds
  let action : Lean.MacroM Lean.Syntax :=
    Lean.Elab.Term.expandWhereDeclsOpt whereDeclsOpt body
  match (action ctx).run default with
  | .ok res _ => .ok res
  | .error _ _ => .error ()

private def maxFastMacroExpandDepth : Nat := 64

private def isTacticBlockKind (k : Lean.SyntaxNodeKind) : Bool :=
  k == ``Lean.Parser.Term.byTactic ||
  k == ``Lean.Parser.Term.byTactic' ||
  k == ``Lean.Parser.Term.binderTactic ||
  k == ``Lean.Parser.Command.monotonicityBy ||
  k == ``Lean.Parser.Tactic.tacticSeq ||
  k == ``Lean.Parser.Tactic.tacticSeq1Indented ||
  k == ``Lean.Parser.Tactic.tacticSeqBracketed ||
  k == ``Lean.Parser.Tactic.by?

private def isQuotSyntax (stx : Lean.Syntax) : Bool :=
  stx.isQuot ||
  stx.getKind == ``Lean.Parser.Term.precheckedQuot ||
  stx.getKind == ``Lean.Parser.Tactic.quotSeq

private partial def checkSkippedSyntaxSafe (stx : Lean.Syntax) (skipElab : Bool)
    (env : Lean.Environment) (opts : Lean.Options) (currNs : Lean.Name)
    (parsedOpen trueOpen : List Lean.OpenDecl) (dropped : Std.HashSet Lean.Name)
    (localSt : FastLocalState) (droppedOpened : Std.HashSet Lean.Name)
    (hooks : FastPathEnvHooks) (handlers : Lean.NameMap (List Lean.Elab.DerivingHandler))
    (incompleteEnv : Bool) (depth : Nat) : Bool :=
  match stx with
  | .node _ k args =>
    if k == ``Lean.Parser.Command.versoCommentBody then
      false
    else if incompleteEnv && isQuotSyntax stx then
      false
    else if k == ``Lean.Parser.Term.attrInstance then
      if !isClosedSyntaxInertAttr stx || hooks.customMacroKinds.contains k then
        false
      else
        let attr := stx[1]
        let ak := attr.getKind
        if ak == ``Lean.Parser.Attr.ext &&
            (!hooks.customMacrosOnCoreKinds.isEmpty || hooks.hasCustomTacticOnCoreKind) then
          false
        else if hooks.customMacroKinds.contains ak ||
            ((!hooks.customMacrosOnCoreKinds.isEmpty || hooks.hasCustomTacticOnCoreKind) &&
              hooks.coreMacroKinds.contains ak) then
          false
        else
          checkSkippedSyntaxSafe stx[0] false env opts currNs parsedOpen trueOpen dropped localSt
            droppedOpened hooks handlers incompleteEnv depth &&
          attr.getArgs.all fun a =>
            checkSkippedSyntaxSafe a false env opts currNs parsedOpen trueOpen dropped localSt
              droppedOpened hooks handlers incompleteEnv depth
    else if k == ``Lean.Parser.Command.derivingClass then
      hooks.customMacrosOnCoreKinds.isEmpty &&
      !hooks.hasCustomTacticOnCoreKind &&
      !hooks.customMacroKinds.contains k &&
      isClosedSyntaxInertDerivingClass stx env opts currNs trueOpen dropped localSt
        droppedOpened handlers
    else if k == ``Lean.Parser.Term.«open» || k == ``Lean.Parser.Tactic.«open» then
      if args.size < 4 || hooks.customMacroKinds.contains k ||
          (!skipElab && hooks.customTacticElabKinds.contains k) then
        false
      else
        match checkOpenDeclInScope env opts currNs parsedOpen trueOpen dropped localSt
            droppedOpened hooks.scopedPrefixes hooks.scopedHookNamespaces args[1]! with
        | none => false
        | some (nextParsed, nextTrue, nextDroppedOpened) =>
          checkSkippedSyntaxSafe args[3]! skipElab env opts currNs nextParsed nextTrue
            dropped localSt nextDroppedOpened hooks handlers incompleteEnv depth
    else if skipElab then
      args.all fun a =>
        checkSkippedSyntaxSafe a true env opts currNs parsedOpen trueOpen dropped localSt
          droppedOpened hooks handlers incompleteEnv depth
    else
      if !opts.getBool `debug.byAsSorry false &&
          (hooks.hasCustomTacticOnCoreKind || !hooks.customMacrosOnCoreKinds.isEmpty) then
        false
      else if (k == ``Lean.Parser.Term.«set_option» || k == ``Lean.Parser.Tactic.«set_option») &&
          (hooks.hasCustomTacticOnCoreKind || !hooks.customMacrosOnCoreKinds.isEmpty) then
        false
      else if hooks.customTermElabKinds.contains k || hooks.customTacticElabKinds.contains k then
        false
      else if isTacticBlockKind k && hooks.hasCustomTacticOnCoreKind then
        false
      else if k == ``Lean.Parser.Command.declValEqns &&
          (hooks.customMacrosOnCoreKinds.contains ``Lean.Parser.Term.match ||
           hooks.customMacrosOnCoreKinds.contains ``Lean.Parser.Term.letrec) then
        if depth == 0 then
          false
        else
          match expandDeclValEqnsPure env opts currNs trueOpen incompleteEnv
              hooks.sysrootMacroDecls hooks.scopedMacroKinds stx with
          | .error () => false
          | .ok expanded =>
            checkSkippedSyntaxSafe expanded false env opts currNs parsedOpen trueOpen dropped
              localSt droppedOpened hooks handlers incompleteEnv (depth - 1) &&
            (if stx[0].getNumArgs >= 2 then
              checkSkippedSyntaxSafe stx[0][1] false env opts currNs parsedOpen trueOpen dropped
                localSt droppedOpened hooks handlers incompleteEnv depth
            else true)
      else if k == ``Lean.Parser.Command.whereStructInst &&
          (hooks.customMacrosOnCoreKinds.contains ``Lean.Parser.Term.structInst ||
           hooks.customMacrosOnCoreKinds.contains ``Lean.Parser.Term.letrec) then
        if depth == 0 then
          false
        else
          match expandWhereStructInstPure env opts currNs trueOpen incompleteEnv
              hooks.sysrootMacroDecls hooks.scopedMacroKinds stx with
          | .error () => false
          | .ok expanded =>
            checkSkippedSyntaxSafe expanded false env opts currNs parsedOpen trueOpen dropped
              localSt droppedOpened hooks handlers incompleteEnv (depth - 1)
      else if k == ``Lean.Parser.Command.declValSimple &&
          hooks.customMacrosOnCoreKinds.contains ``Lean.Parser.Term.letrec &&
          args.size >= 4 && !args[3]!.isNone then
        if depth == 0 then
          false
        else
          match expandDeclValSimpleWherePure env opts currNs trueOpen incompleteEnv
              hooks.sysrootMacroDecls hooks.scopedMacroKinds args[3]! args[1]! with
          | .error () => false
          | .ok expanded =>
            checkSkippedSyntaxSafe expanded false env opts currNs parsedOpen trueOpen dropped
              localSt droppedOpened hooks handlers incompleteEnv (depth - 1) &&
            checkSkippedSyntaxSafe args[2]! false env opts currNs parsedOpen trueOpen dropped
              localSt droppedOpened hooks handlers incompleteEnv depth
      else
        let shouldExpandNonCore := hooks.customMacroKinds.contains k
        let shouldExpandCore :=
          (!hooks.customMacrosOnCoreKinds.isEmpty || hooks.hasCustomTacticOnCoreKind) &&
          hooks.coreMacroKinds.contains k
        if shouldExpandNonCore || shouldExpandCore then
          match tryExpandMacrosPure env opts currNs trueOpen incompleteEnv
              hooks.sysrootMacroDecls hooks.scopedMacroKinds (!shouldExpandCore) stx with
          | .error () => false
          | .ok (some expanded) =>
            if depth == 0 then
              false
            else
              checkSkippedSyntaxSafe expanded false env opts currNs parsedOpen trueOpen dropped
                localSt droppedOpened hooks handlers incompleteEnv (depth - 1)
          | .ok none =>
            args.all fun a =>
              checkSkippedSyntaxSafe a false env opts currNs parsedOpen trueOpen dropped localSt
                droppedOpened hooks handlers incompleteEnv depth
        else
          args.all fun a =>
            checkSkippedSyntaxSafe a false env opts currNs parsedOpen trueOpen dropped localSt
              droppedOpened hooks handlers incompleteEnv depth
  | .ident _ _ val _ =>
    if !skipElab then
      let clean := val.eraseMacroScopes
      let noRoot := clean.replacePrefix `_root_ .anonymous
      let isAutoParamIdent :=
        noRoot == ``autoParam ||
        (match clean with | .str _ "autoParam" => true | _ => false) ||
        trueOpen.any fun
          | .explicit aliasName target => aliasName == clean && target == ``autoParam
          | _ => false
      !isAutoParamIdent
    else
      true
  | _ => true

private def isValidNamespaceName : Lean.Name → Bool
  | .anonymous => true
  | .str p s => s != "_root_" && isValidNamespaceName p
  | .num _ _ => false

private def declExpandedNamespacePrefix? (decl : Lean.Syntax) : Except Unit (Option Lean.Name) :=
  let dk := decl.getKind
  let rawId? : Option Lean.Name :=
    if dk == ``Lean.Parser.Command.«abbrev» ||
        dk == ``Lean.Parser.Command.definition ||
        dk == ``Lean.Parser.Command.«theorem» ||
        dk == ``Lean.Parser.Command.«opaque» ||
        dk == ``Lean.Parser.Command.«axiom» ||
        dk == ``Lean.Parser.Command.«inductive» ||
        dk == ``Lean.Parser.Command.classInductive ||
        dk == ``Lean.Parser.Command.«structure» then
      if decl.getNumArgs >= 2 then
        some (Lean.Elab.expandDeclIdCore decl[1]).1
      else
        none
    else if dk == ``Lean.Parser.Command.«instance» then
      if decl.getNumArgs >= 4 && !decl[3].isNone then
        some (Lean.Elab.expandDeclIdCore decl[3][0]).1
      else
        none
    else
      none
  match rawId? with
  | none => .ok none
  | some rawId =>
    let cleanId := rawId.eraseMacroScopes
    if (`_root_).isPrefixOf cleanId then
      if isValidNamespaceName (cleanId.replacePrefix `_root_ .anonymous) then
        .ok none
      else
        .error ()
    else
      match cleanId with
      | .str .anonymous _ => .ok none
      | .str pre _ =>
        if isValidNamespaceName pre then .ok (some pre) else .error ()
      | _ => .error ()

private def activatesHookedNamespace (currNs ns : Lean.Name)
    (scopedHookNs : Std.HashSet Lean.Name) : Bool :=
  let rec go : Lean.Name → Bool
    | .anonymous => false
    | n@(.str p _) => scopedHookNs.contains (currNs ++ n) || go p
    | .num _ _ => true
  go ns

private def isClosedSyntaxInertDecl (cmd : Lean.Syntax)
    (env : Lean.Environment) (opts : Lean.Options) (currNs : Lean.Name)
    (parsedOpen trueOpen : List Lean.OpenDecl) (dropped : Std.HashSet Lean.Name)
    (localSt : FastLocalState) (droppedOpened : Std.HashSet Lean.Name)
    (hooks : FastPathEnvHooks) (handlers : Lean.NameMap (List Lean.Elab.DerivingHandler))
    (incompleteEnv : Bool) : Bool :=
  if cmd.getKind != ``Lean.Parser.Command.declaration ||
      cmd.getNumArgs != 2 ||
      cmd[0].getKind != ``Lean.Parser.Command.declModifiers ||
      !isClosedSyntaxInertDeclInnerKind cmd[1].getKind then
    false
  else
    let decl := cmd[1]
    match declExpandedNamespacePrefix? decl with
    | .error () => false
    | .ok expandedPre? =>
      let (hooked, effectiveCurrNs) := match expandedPre? with
        | none => (false, currNs)
        | some pre => (activatesHookedNamespace currNs pre hooks.scopedHookNamespaces, currNs ++ pre)
      if hooked then
        false
      else
        let byAsSorry := opts.getBool `debug.byAsSorry false
        let hasWhereClause := decl.getNumArgs >= 4 && decl[3].getNumArgs >= 4 && !decl[3][3].isNone
        let letrecHooked := hooks.customMacroKinds.contains ``Lean.Parser.Term.letrec ||
          hooks.customMacrosOnCoreKinds.contains ``Lean.Parser.Term.letrec
        if byAsSorry &&
            !(hasWhereClause && letrecHooked) &&
            decl.getKind == ``Lean.Parser.Command.«theorem» &&
            decl.getNumArgs >= 4 &&
            decl[3].getKind == ``Lean.Parser.Command.declValSimple &&
            decl[3].getNumArgs >= 2 &&
            decl[3][1].getKind == ``Lean.Parser.Term.byTactic then
          let modOk := checkSkippedSyntaxSafe cmd[0] false env opts effectiveCurrNs parsedOpen trueOpen
            dropped localSt droppedOpened hooks handlers incompleteEnv maxFastMacroExpandDepth
          let headOk := Id.run do
            for i in [:3] do
              if !checkSkippedSyntaxSafe decl[i]! false env opts effectiveCurrNs parsedOpen trueOpen
                  dropped localSt droppedOpened hooks handlers incompleteEnv maxFastMacroExpandDepth then
                return false
            return true
          let byOk := checkSkippedSyntaxSafe decl[3][1] true env opts effectiveCurrNs parsedOpen trueOpen
            dropped localSt droppedOpened hooks handlers incompleteEnv maxFastMacroExpandDepth
          let tailOk := Id.run do
            let dv := decl[3]
            for i in [2:dv.getNumArgs] do
              if !checkSkippedSyntaxSafe dv[i]! false env opts effectiveCurrNs parsedOpen trueOpen
                  dropped localSt droppedOpened hooks handlers incompleteEnv maxFastMacroExpandDepth then
                return false
            return true
          modOk && headOk && byOk && tailOk
        else
          checkSkippedSyntaxSafe cmd[0] false env opts effectiveCurrNs parsedOpen trueOpen
            dropped localSt droppedOpened hooks handlers incompleteEnv maxFastMacroExpandDepth &&
          checkSkippedSyntaxSafe decl false env opts effectiveCurrNs parsedOpen trueOpen
            dropped localSt droppedOpened hooks handlers incompleteEnv maxFastMacroExpandDepth

private def isSetOptionValueCompatible (valStx : Lean.Syntax) (defVal : Lean.DataValue) : Bool :=
  match defVal with
  | .ofBool _ =>
    match valStx with
    | .atom _ "true" | .atom _ "false" => true
    | _ => false
  | .ofNat _ => valStx.isNatLit?.isSome
  | .ofString _ => valStx.isStrLit?.isSome
  | _ => false

private def applyInSetOption (opts : Lean.Options) (optName : Lean.Name)
    (valStx : Lean.Syntax) : Lean.Options :=
  match valStx with
  | .atom _ "true" => opts.setBool optName true
  | .atom _ "false" => opts.setBool optName false
  | _ =>
    if let some n := valStx.isNatLit? then opts.set optName n
    else if let some s := valStx.isStrLit? then opts.set optName s
    else opts

private partial def isClosedSyntaxInertInCmd (cmd : Lean.Syntax)
    (env : Lean.Environment) (opts : Lean.Options) (currNs : Lean.Name)
    (parsedOpen trueOpen : List Lean.OpenDecl)
    (dropped : Std.HashSet Lean.Name) (localSt : FastLocalState)
    (droppedOpened : Std.HashSet Lean.Name) (hooks : FastPathEnvHooks)
    (handlers : Lean.NameMap (List Lean.Elab.DerivingHandler))
    (optionDecls : Lean.OptionDecls) (incompleteEnv : Bool) : Bool :=
  if isClosedSyntaxInertDecl cmd env opts currNs parsedOpen trueOpen dropped localSt
        droppedOpened hooks handlers incompleteEnv ||
      isPlainMarkdownModuleDoc cmd then
    true
  else if cmd.getKind == ``Lean.Parser.Command.«in» && cmd.getNumArgs >= 3 then
    let lhs := cmd[0]
    let rhs := cmd[2]
    let lk := lhs.getKind
    if lk == ``Lean.Parser.Command.«open» then
      if lhs.getNumArgs < 2 then
        false
      else
        match checkOpenDeclInScope env opts currNs parsedOpen trueOpen dropped localSt
            droppedOpened hooks.scopedPrefixes hooks.scopedHookNamespaces lhs[1] with
        | none => false
        | some (nextParsed, nextTrue, nextDroppedOpened) =>
          isClosedSyntaxInertInCmd rhs env opts currNs nextParsed nextTrue dropped localSt
            nextDroppedOpened hooks handlers optionDecls incompleteEnv
    else if lk == ``Lean.Parser.Command.«set_option» then
      if lhs.getNumArgs >= 4 && lhs[1].isIdent then
        let optName := lhs[1].getId.eraseMacroScopes
        match optionDecls.find? optName with
        | some decl =>
          if isSetOptionValueCompatible lhs[3] decl.defValue then
            let nextOpts := applyInSetOption opts optName lhs[3]
            isClosedSyntaxInertInCmd rhs env nextOpts currNs parsedOpen trueOpen dropped localSt
              droppedOpened hooks handlers optionDecls incompleteEnv
          else
            false
        | none => false
      else
        false
    else if lk == ``Lean.Parser.Command.«variable» || lk == ``Lean.Parser.Command.omit then
      checkSkippedSyntaxSafe lhs false env opts currNs parsedOpen trueOpen dropped localSt
        droppedOpened hooks handlers incompleteEnv maxFastMacroExpandDepth &&
        isClosedSyntaxInertInCmd rhs env opts currNs parsedOpen trueOpen dropped localSt
          droppedOpened hooks handlers optionDecls incompleteEnv
    else if lk == ``Lean.Parser.Command.include ||
        lk == ``Lean.Parser.Command.«universe» then
      isClosedSyntaxInertInCmd rhs env opts currNs parsedOpen trueOpen dropped localSt
        droppedOpened hooks handlers optionDecls incompleteEnv
    else
      false
  else
    false

private partial def hasDerivingClass : Lean.Syntax → Bool
  | .node _ k args =>
    k == ``Lean.Parser.Command.derivingClass || args.any hasDerivingClass
  | _ => false

private partial def recordSkippedCmdNamespaces (cmd : Lean.Syntax) (currNs : Lean.Name)
    (st : FastLocalState) : FastLocalState :=
  let st := { st with skippedAnyDecl := true }
  if cmd.getKind == ``Lean.Parser.Command.«in» && cmd.getNumArgs >= 3 then
    recordSkippedCmdNamespaces cmd[2] currNs st
  else if cmd.getKind == ``Lean.Parser.Command.declaration && cmd.getNumArgs == 2 then
    let decl := cmd[1]
    let dk := decl.getKind
    let namedDecl :=
      dk == ``Lean.Parser.Command.«abbrev» ||
      dk == ``Lean.Parser.Command.definition ||
      dk == ``Lean.Parser.Command.«theorem» ||
      dk == ``Lean.Parser.Command.«opaque» ||
      dk == ``Lean.Parser.Command.«axiom» ||
      dk == ``Lean.Parser.Command.«inductive» ||
      dk == ``Lean.Parser.Command.«coinductive» ||
      dk == ``Lean.Parser.Command.classInductive ||
      dk == ``Lean.Parser.Command.«structure»
    if namedDecl && decl.getNumArgs >= 2 then
      let (rawId, _) := Lean.Elab.expandDeclIdCore decl[1]
      let cleanId := rawId.eraseMacroScopes
      let fullName :=
        if (`_root_).isPrefixOf cleanId then cleanId.replacePrefix `_root_ .anonymous
        else currNs ++ cleanId
      {
        st with
        localSkippedNs := insertNamePrefixes st.localSkippedNs fullName
        skippedDeclPrefixes := st.skippedDeclPrefixes.insert fullName
        hasSkippedGeneratedInst := st.hasSkippedGeneratedInst || hasDerivingClass decl
      }
    else if dk == ``Lean.Parser.Command.«instance» then
      if decl.getNumArgs >= 4 && !decl[3].isNone then
        let (rawId, _) := Lean.Elab.expandDeclIdCore decl[3][0]
        let cleanId := rawId.eraseMacroScopes
        let fullName :=
          if (`_root_).isPrefixOf cleanId then cleanId.replacePrefix `_root_ .anonymous
          else currNs ++ cleanId
        {
          st with
          localSkippedNs := insertNamePrefixes st.localSkippedNs fullName
          skippedDeclPrefixes := st.skippedDeclPrefixes.insert fullName
          hasSkippedGeneratedInst := st.hasSkippedGeneratedInst || hasDerivingClass decl
        }
      else
        { st with hasSkippedGeneratedInst := true }
    else if dk == ``Lean.Parser.Command.«example» then
      let exName := currNs ++ `_example
      {
        st with
        localSkippedNs := insertNamePrefixes st.localSkippedNs exName
        skippedDeclPrefixes := st.skippedDeclPrefixes.insert exName
      }
    else
      st
  else
    st

private inductive OpenClassification where
  | elabDirectly
  | applyReduced (newOpenDecls : List Lean.OpenDecl) (toActivate : Array Lean.Name)
      (extraDroppedOpened : Std.HashSet Lean.Name)
  | needFallback

private def classifyStandaloneOpen (env : Lean.Environment) (currNs : Lean.Name)
    (openDecls : List Lean.OpenDecl) (usedReducedEnv : Bool)
    (dropped : Std.HashSet Lean.Name) (localSt : FastLocalState)
    (scopedPrefixes : Std.HashSet Lean.Name) (openCmd : Lean.Syntax) :
    OpenClassification := Id.run do
  if openCmd.getKind != ``Lean.Parser.Command.«open» || openCmd.getNumArgs < 2 then
    return .needFallback
  let decl := openCmd[1]
  let dk := decl.getKind
  let mut curOpen := openDecls
  let mut toActivate : Array Lean.Name := #[]
  let mut extraDroppedOpened : Std.HashSet Lean.Name := {}
  let mut usedDropped := false
  if dk == ``Lean.Parser.Command.openSimple then
    if decl.getNumArgs < 1 then return .needFallback
    for idStx in decl[0].getArgs do
      if !idStx.isIdent then return .needFallback
      let id := idStx.getId.eraseMacroScopes
      if hitsLocalSkipped localSt currNs curOpen id then return .needFallback
      let envRes := Lean.ResolveName.resolveNamespace env currNs curOpen id
      let fullRes := resolveFullNamespace env dropped currNs curOpen id
      if fullRes.isEmpty then return .needFallback
      if envRes == fullRes then
        for ns in fullRes do
          curOpen := Lean.OpenDecl.simple ns [] :: curOpen
          toActivate := toActivate.push ns
      else if usedReducedEnv && envRes.isEmpty && !fullRes.any scopedPrefixes.contains then
        usedDropped := true
        for ns in fullRes do
          curOpen := Lean.OpenDecl.simple ns [] :: curOpen
      else
        return .needFallback
    if usedDropped then
      return .applyReduced curOpen toActivate extraDroppedOpened
    else
      return .elabDirectly
  else if dk == ``Lean.Parser.Command.openScoped then
    if decl.getNumArgs < 2 then return .needFallback
    for idStx in decl[1].getArgs do
      if !idStx.isIdent then return .needFallback
      let id := idStx.getId.eraseMacroScopes
      if hitsLocalSkipped localSt currNs curOpen id then return .needFallback
      let envRes := Lean.ResolveName.resolveNamespace env currNs curOpen id
      let fullRes := resolveFullNamespace env dropped currNs curOpen id
      if fullRes.isEmpty then return .needFallback
      if envRes == fullRes then
        for ns in fullRes do
          toActivate := toActivate.push ns
      else if usedReducedEnv && envRes.isEmpty && !fullRes.any scopedPrefixes.contains then
        usedDropped := true
      else
        return .needFallback
    if usedDropped then
      return .applyReduced curOpen toActivate extraDroppedOpened
    else
      return .elabDirectly
  else if dk == ``Lean.Parser.Command.openOnly then
    if decl.getNumArgs < 3 || !decl[0].isIdent then return .needFallback
    let id := decl[0].getId.eraseMacroScopes
    if hitsLocalSkipped localSt currNs curOpen id then return .needFallback
    let envRes := Lean.ResolveName.resolveNamespace env currNs curOpen id
    let fullRes := resolveFullNamespace env dropped currNs curOpen id
    if fullRes.isEmpty then return .needFallback
    if envRes == fullRes then
      return .elabDirectly
    else if usedReducedEnv && envRes.isEmpty then
      for item in decl[2].getArgs do
        if !item.isIdent then return .needFallback
        let itemId := item.getId.eraseMacroScopes
        extraDroppedOpened := extraDroppedOpened.insert itemId
        for ns in fullRes do
          curOpen := Lean.OpenDecl.explicit itemId (ns ++ itemId) :: curOpen
      return .applyReduced curOpen toActivate extraDroppedOpened
    else
      return .needFallback
  else if dk == ``Lean.Parser.Command.openHiding then
    if decl.getNumArgs < 3 || !decl[0].isIdent then return .needFallback
    if !decl[2].getArgs.all (·.isIdent) then return .needFallback
    let id := decl[0].getId.eraseMacroScopes
    if hitsLocalSkipped localSt currNs curOpen id then return .needFallback
    let envRes := Lean.ResolveName.resolveNamespace env currNs curOpen id
    let fullRes := resolveFullNamespace env dropped currNs curOpen id
    match fullRes with
    | [ns] =>
      if envRes == fullRes then
        return .elabDirectly
      else if usedReducedEnv && envRes.isEmpty && !scopedPrefixes.contains ns then
        let exs := decl[2].getArgs.map (·.getId.eraseMacroScopes) |>.toList
        curOpen := Lean.OpenDecl.simple ns exs :: curOpen
        return .applyReduced curOpen toActivate extraDroppedOpened
      else
        return .needFallback
    | _ => return .needFallback
  else if dk == ``Lean.Parser.Command.openRenaming then
    if decl.getNumArgs < 3 || !decl[0].isIdent then return .needFallback
    let id := decl[0].getId.eraseMacroScopes
    if hitsLocalSkipped localSt currNs curOpen id then return .needFallback
    let envRes := Lean.ResolveName.resolveNamespace env currNs curOpen id
    let fullRes := resolveFullNamespace env dropped currNs curOpen id
    match fullRes with
    | [ns] =>
      if envRes == fullRes then
        return .elabDirectly
      else if usedReducedEnv && envRes.isEmpty then
        for item in decl[2].getSepArgs do
          if item.getKind != ``Lean.Parser.Command.openRenamingItem ||
              item.getNumArgs < 3 || !item[0].isIdent || !item[2].isIdent then
            return .needFallback
          let fromId := item[0].getId.eraseMacroScopes
          let toId := item[2].getId.eraseMacroScopes
          extraDroppedOpened := extraDroppedOpened.insert toId
          curOpen := Lean.OpenDecl.explicit toId (ns ++ fromId) :: curOpen
        return .applyReduced curOpen toActivate extraDroppedOpened
      else
        return .needFallback
    | _ => return .needFallback
  else
    return .needFallback

private inductive FastCollectResult where
  | ok (ranges : Array Core.CommandRange)
  | fallbackFull

private partial def collectFrontendCommandsFast (inputCtx : Lean.Parser.InputContext)
    (usedReducedEnv : Bool) (dropped : Std.HashSet Lean.Name)
    (hooks : FastPathEnvHooks)
    (handlers : Lean.NameMap (List Lean.Elab.DerivingHandler))
    (optionDecls : Lean.OptionDecls)
    (localSt : FastLocalState) (acc : Array Core.CommandRange) :
    Lean.Elab.Frontend.FrontendM FastCollectResult := do
  let stBefore ← get
  let prevPos := stBefore.parserState.pos
  let pmCtx := mkParserCtx inputCtx stBefore.commandState
  let (cmd, ps, parseMsgs) :=
    Lean.Parser.parseCommand inputCtx pmCtx.toParserModuleContext stBefore.parserState .empty
  if parseMsgs.hasErrors then
    return .fallbackFull
  modify fun s => {
    s with
    cmdPos := prevPos
    parserState := ps
  }
  let nextPos := ps.pos
  let acc := acc.push { ctx := pmCtx, prevPos, nextPos, stx := cmd }
  let k := cmd.getKind
  if Lean.Parser.isTerminalCommand cmd then
    if k == ``Lean.Parser.Command.«import» then
      return .fallbackFull
    return .ok acc
  let scope := stBefore.commandState.scopes.head!
  let incompleteEnv := usedReducedEnv || localSt.skippedAnyDecl
  let canSkip :=
    isClosedSyntaxInertDecl cmd stBefore.commandState.env scope.opts scope.currNamespace
      scope.openDecls scope.openDecls dropped localSt localSt.droppedOpenedIdents
      hooks handlers incompleteEnv ||
    isPlainMarkdownModuleDoc cmd ||
    ((k == ``Lean.Parser.Command.«variable» || k == ``Lean.Parser.Command.omit) &&
      checkSkippedSyntaxSafe cmd false stBefore.commandState.env scope.opts scope.currNamespace
        scope.openDecls scope.openDecls dropped localSt localSt.droppedOpenedIdents
        hooks handlers incompleteEnv maxFastMacroExpandDepth) ||
    k == ``Lean.Parser.Command.include ||
    (k == ``Lean.Parser.Command.«in» &&
      isClosedSyntaxInertInCmd cmd stBefore.commandState.env scope.opts scope.currNamespace
        scope.openDecls scope.openDecls dropped localSt localSt.droppedOpenedIdents
        hooks handlers optionDecls incompleteEnv)
  if canSkip then
    let nextLocalSt := recordSkippedCmdNamespaces cmd scope.currNamespace localSt
    collectFrontendCommandsFast inputCtx usedReducedEnv dropped hooks handlers optionDecls
      nextLocalSt acc
  else if k == ``Lean.Parser.Command.«namespace» ||
      k == ``Lean.Parser.Command.«section» ||
      k == ``Lean.Parser.Command.«end» ||
      k == ``Lean.Parser.Command.«set_option» ||
      k == ``Lean.Parser.Command.«universe» then
    Lean.Elab.Frontend.elabCommandAtFrontend cmd
    let stAfter ← get
    let hasErr := stAfter.commandState.messages.hasErrors ||
      (collectSnapshotErrors stAfter.commandState.snapshotTasks {}).hasErrors
    unless stAfter.commandState.snapshotTasks.isEmpty do
      modify fun s => { s with commandState := { s.commandState with snapshotTasks := #[] } }
    if hasErr then
      return .fallbackFull
    collectFrontendCommandsFast inputCtx usedReducedEnv dropped hooks handlers optionDecls
      localSt acc
  else if k == ``Lean.Parser.Command.«open» then
    match classifyStandaloneOpen stBefore.commandState.env scope.currNamespace scope.openDecls
        usedReducedEnv dropped localSt hooks.scopedPrefixes cmd with
    | .needFallback =>
      return .fallbackFull
    | .elabDirectly =>
      Lean.Elab.Frontend.elabCommandAtFrontend cmd
      let stAfter ← get
      let hasErr := stAfter.commandState.messages.hasErrors ||
        (collectSnapshotErrors stAfter.commandState.snapshotTasks {}).hasErrors
      unless stAfter.commandState.snapshotTasks.isEmpty do
        modify fun s => { s with commandState := { s.commandState with snapshotTasks := #[] } }
      if hasErr then
        return .fallbackFull
      collectFrontendCommandsFast inputCtx usedReducedEnv dropped hooks handlers optionDecls
        localSt acc
    | .applyReduced newOpenDecls toActivate extraDroppedOpened =>
      Lean.Elab.Frontend.runCommandElabM do
        Lean.Elab.Command.modifyScope fun sc => { sc with openDecls := newOpenDecls }
        for ns in toActivate do
          Lean.activateScoped ns
      let mergedDroppedOpened := extraDroppedOpened.fold (init := localSt.droppedOpenedIdents) (·.insert ·)
      let nextLocalSt := {
        localSt with
        skippedAnyDecl := true
        droppedOpenedIdents := mergedDroppedOpened
      }
      collectFrontendCommandsFast inputCtx usedReducedEnv dropped hooks handlers optionDecls
        nextLocalSt acc
  else
    return .fallbackFull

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
  deriving BEq

private structure PrefixCacheEntry where
  level : Lean.OLeanLevel
  imports : Array Lean.Import
  state : Lean.ImportState
  artChecks : Array (Lean.Name × Option (Array (Array System.FilePath)))
  privateBytes : Nat
  totalBytes : Nat

private structure LastEnvCache where
  key : HeaderCacheKey
  env : Lean.Environment
  artChecks : Array (Lean.Name × Option (Array (Array System.FilePath)))
  hooks : FastPathEnvHooks

private structure BoundWorkerState where
  procKey : ProcessRuntimeKey
  lastEnv? : Option LastEnvCache
  prefixes : Array PrefixCacheEntry
  runtimeOnlyMods : Std.HashSet Lean.Name

private def mkEnvArtChecks (env : Lean.Environment)
    (arts : Lean.NameMap Lean.ImportArtifacts) :
    Array (Lean.Name × Option (Array (Array System.FilePath))) :=
  env.header.modules.map fun m =>
    (m.module, arts.find? m.module |>.map (·.toArrays))

private def matchesArtChecks (arts : Lean.NameMap Lean.ImportArtifacts)
    (artChecks : Array (Lean.Name × Option (Array (Array System.FilePath)))) : Bool :=
  artChecks.all fun (modName, expected?) =>
    (arts.find? modName |>.map (·.toArrays)) == expected?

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
    (opts : Lean.Options)
    (arts : Lean.NameMap Lean.ImportArtifacts) (prefixes : Array PrefixCacheEntry)
    (cachePrefixLens : Array Nat) (allowCaching : Bool)
    (runtimeOnlyRef : IO.Ref (Std.HashSet Lean.Name)) :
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
  let runtimeOnlyMods ← runtimeOnlyRef.get
  enableInitializers
  Lean.withImporting do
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
    let env ← try
      Lean.finalizeImport (leakEnv := false) (loadExts := true) (level := level)
        sFinal imports opts 0
    catch err =>
      if isModule && !inServer then
        match ← (Lean.finalizeImport (leakEnv := false) (loadExts := false) (level := level)
            sFinal imports opts 0).toBaseIO with
        | .ok preEnv =>
          runtimeOnlyRef.modify (recordRuntimeOnlyMods isModule inServer preEnv)
        | .error _ => pure ()
      throw err
    runtimeOnlyRef.modify (recordRuntimeOnlyMods isModule inServer env)
    if allowCaching && cachePrefixLens.contains imports.size && curIdx < imports.size then
      newEntries := newEntries.push (mkPrefixEntry level imports sFinal env arts)
    let totalPrivBytes := envPrivateBytes env
    let deltaPrivBytes := totalPrivBytes - basePrivateBytes
    let deltaTotalBytes := envTotalBytes env - baseTotalBytes
    return .loaded env (insertPrefixEntries prefixes newEntries) deltaPrivBytes deltaTotalBytes

private structure LoadBaseResult where
  env : Lean.Environment
  hooks : FastPathEnvHooks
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
  let hasCustomPlugins := !filteredPlugins.isEmpty
  match binding with
  | .bound st =>
    if st.procKey != cacheKey.procKey then
      throw <| IO.userError s!"worker process is bound to a different runtime environment; refusing to reuse worker for {req.relPath}"
    if let some last := st.lastEnv? then
      if last.key == cacheKey && matchesArtChecks req.setup.importArts last.artChecks then
        return {
          env := last.env
          hooks := last.hooks
          headerMsgs
          nextBinding := .bound st
          deltaPrivateBytes := 0
          deltaTotalBytes := 0
          reusedEnv := true
          retryFresh := false
        }
    let boundProcKey := st.procKey
    let prefixes := st.prefixes
    let runtimeOnlyRef ← IO.mkRef st.runtimeOnlyMods
    try
      match ← importWithPrefixCache imports isModule opts req.setup.importArts prefixes
          cachePrefixLens true runtimeOnlyRef with
      | .retryFresh =>
        let emptyEnv ← Lean.mkEmptyEnvironment
        let curRuntimeOnly ← runtimeOnlyRef.get
        return {
          env := emptyEnv
          hooks := {}
          headerMsgs
          nextBinding := .bound {
            procKey := boundProcKey
            lastEnv? := none
            prefixes
            runtimeOnlyMods := curRuntimeOnly
          }
          deltaPrivateBytes := 0
          deltaTotalBytes := 0
          reusedEnv := false
          retryFresh := true
        }
      | .loaded nextEnv nextPrefixes deltaPrivBytes deltaTotalBytes =>
        let nextRuntimeOnly ← runtimeOnlyRef.get
        let sysroot ←
          if req.leanSysroot != "" then pure (System.FilePath.mk req.leanSysroot)
          else Lean.findSysroot
        let hooks ← buildFastPathEnvHooks nextEnv hasCustomPlugins sysroot req.setup.importArts
        let nextState : BoundWorkerState := {
          procKey := boundProcKey
          lastEnv? := some {
            key := cacheKey
            env := nextEnv
            artChecks := mkEnvArtChecks nextEnv req.setup.importArts
            hooks
          }
          prefixes := nextPrefixes
          runtimeOnlyMods := nextRuntimeOnly
        }
        return {
          env := nextEnv
          hooks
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
      let curRuntimeOnly ← runtimeOnlyRef.get
      return {
        env := emptyEnv
        hooks := {}
        headerMsgs := msgs
        nextBinding := .bound {
          procKey := boundProcKey
          lastEnv? := none
          prefixes
          runtimeOnlyMods := curRuntimeOnly
        }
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
    enableInitializers
    unless filteredPlugins.isEmpty do
      Lean.withImporting do
        filteredPlugins.forM fun { path, initFn? } => Lean.loadPlugin path initFn?
    let runtimeOnlyRef ← IO.mkRef ({} : Std.HashSet Lean.Name)
    try
      match ← importWithPrefixCache imports isModule opts req.setup.importArts #[]
          cachePrefixLens isLoop runtimeOnlyRef with
      | .retryFresh =>
        throw <| IO.userError "internal error: unexpected fresh retry on unbound worker"
      | .loaded env nextPrefixes deltaPrivBytes deltaTotalBytes =>
        let curRuntimeOnly ← runtimeOnlyRef.get
        let hooks ← buildFastPathEnvHooks env hasCustomPlugins sysroot req.setup.importArts
        let nextBinding :=
          if isLoop then
            .bound {
              procKey := cacheKey.procKey
              lastEnv? := some {
                key := cacheKey
                env
                artChecks := mkEnvArtChecks env req.setup.importArts
                hooks
              }
              prefixes := nextPrefixes
              runtimeOnlyMods := curRuntimeOnly
            }
          else
            .oneShot
        return {
          env
          hooks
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
      let curRuntimeOnly ← runtimeOnlyRef.get
      let nextBinding :=
        if isLoop then
          .bound {
            procKey := cacheKey.procKey
            lastEnv? := none
            prefixes := #[]
            runtimeOnlyMods := curRuntimeOnly
          }
        else
          .oneShot
      return {
        env
        hooks := {}
        headerMsgs := msgs
        nextBinding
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
  fallbackFull : Bool

private def analyzeTargetWithState
    (prepareEnv : WorkerRequest → System.FilePath → Lean.Name → Lean.Environment → Lean.Environment)
    (req : WorkerRequest) (cachePrefixLens : Array Nat) (fastPath : Bool)
    (reducedImports? : Option (Array Lean.Import)) (droppedNamespaces : Array Lean.Name)
    (binding : WorkerBinding) :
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
  let fullImports := req.setup.imports?.getD (headerSyntax.imports (includeInit := true))
  let (imports, usedReducedEnv) :=
    if fastPath then
      match reducedImports? with
      | some red => (red, true)
      | none => (fullImports, false)
    else
      (fullImports, false)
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
  }
  let loaded ←
    loadBaseEnv req inputCtx headerParserState.pos headerMsgs imports isModule opts
      filteredPlugins cacheKey cachePrefixLens binding
  if loaded.retryFresh then
    return {
      comments := #[]
      nextBinding := loaded.nextBinding
      deltaPrivateBytes := 0
      deltaTotalBytes := 0
      reusedEnv := false
      retryFresh := true
      fallbackFull := false
    }
  if fastPath && (loaded.headerMsgs.hasErrors || !loaded.hooks.fastPathSafe) then
    return {
      comments := #[]
      nextBinding := loaded.nextBinding
      deltaPrivateBytes := loaded.deltaPrivateBytes
      deltaTotalBytes := loaded.deltaTotalBytes
      reusedEnv := loaded.reusedEnv
      retryFresh := false
      fallbackFull := true
    }
  let baseEnv := loaded.env
  let env := baseEnv.setMainModule mainModule |>.setModulePackage req.setup.package?
  let hdrMsgs := Lean.Elab.checkDeprecatedImports env imports opts inputCtx headerParserState.pos
    loaded.headerMsgs (some headerSyntax) (some headerSyntax)
  let hdrMsgs := Lean.Elab.checkModuleNamePortability mainModule inputCtx headerParserState.pos hdrMsgs
  if hdrMsgs.hasErrors then
    if fastPath then
      return {
        comments := #[]
        nextBinding := loaded.nextBinding
        deltaPrivateBytes := loaded.deltaPrivateBytes
        deltaTotalBytes := loaded.deltaTotalBytes
        reusedEnv := loaded.reusedEnv
        retryFresh := false
        fallbackFull := true
      }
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
  let (cmdRanges, finalState) ←
    if fastPath then
      let droppedSet := droppedNamespaces.foldl (init := ({} : Std.HashSet Lean.Name)) fun acc ns =>
        if env.isNamespace ns then acc else acc.insert ns
      let handlers ← Lean.Elab.derivingHandlersRef.get
      let optionDecls ← Lean.getOptionDecls
      let (fastRes, st) ←
        ((collectFrontendCommandsFast inputCtx usedReducedEnv droppedSet loaded.hooks
          handlers optionDecls {} #[initialRange]).run { inputCtx }).run initFrontendState
      match fastRes with
      | .fallbackFull =>
        return {
          comments := #[]
          nextBinding := loaded.nextBinding
          deltaPrivateBytes := loaded.deltaPrivateBytes
          deltaTotalBytes := loaded.deltaTotalBytes
          reusedEnv := loaded.reusedEnv
          retryFresh := false
          fallbackFull := true
        }
      | .ok ranges =>
        pure (ranges, st)
    else
      let ((ranges, cmdErrMsgs), st) ←
        ((collectFrontendCommands inputCtx #[initialRange] {}).run { inputCtx }).run initFrontendState
      if cmdErrMsgs.hasErrors then
        let errText ← formatErrors inputCtx.fileName req.absFile req.relPath cmdErrMsgs
        throw <| IO.userError s!"elaboration error in {req.relPath}:\n{errText}"
      pure (ranges, st)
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
  | .error e =>
    if fastPath then
      return {
        comments := #[]
        nextBinding := loaded.nextBinding
        deltaPrivateBytes := loaded.deltaPrivateBytes
        deltaTotalBytes := loaded.deltaTotalBytes
        reusedEnv := loaded.reusedEnv
        retryFresh := false
        fallbackFull := true
      }
    throw <| IO.userError s!"comment audit error in {req.relPath}: {e}"
  | .ok acc =>
    return {
      comments := Core.sourceOrder acc
      nextBinding := loaded.nextBinding
      deltaPrivateBytes := loaded.deltaPrivateBytes
      deltaTotalBytes := loaded.deltaTotalBytes
      reusedEnv := loaded.reusedEnv
      retryFresh := false
      fallbackFull := false
    }

def analyzeTarget (req : WorkerRequest)
    (prepareEnv : WorkerRequest → System.FilePath → Lean.Name → Lean.Environment → Lean.Environment :=
      fun _ _ _ env => env) :
    IO (Array Core.Comment) := do
  let outcome ← analyzeTargetWithState prepareEnv req #[] false none #[] .oneShot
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
            analyzeTargetWithState prepareEnv lreq.request lreq.cachePrefixLens
              lreq.fastPath lreq.reducedImports? lreq.droppedNamespaces prevBinding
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
          else if outcome.fallbackFull then
            binding := outcome.nextBinding
            let resp : LoopResponse := {
              reqId := lreq.reqId
              relPath := lreq.request.relPath
              ok := true
              envPrivateBytes := outcome.deltaPrivateBytes
              envDeltaTotalBytes := outcome.deltaTotalBytes
              reusedEnv := outcome.reusedEnv
              retryFresh := false
              fallbackFull := true
            }
            stdout.putStrLn (Lean.toJson resp).compress
            stdout.flush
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
                fallbackFull := false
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

private structure ScannedModMeta where
  loadedOk : Bool
  isTransparent : Bool
  isModule : Bool
  imports : Array Lean.Import
  namespaces : Array Lean.Name
  deriving Inhabited

private def opaqueExtNameSet : Std.HashSet Lean.Name :=
  [
    Lean.Parser.parserExtension.ext.name,
    Lean.aliasExtension.name,
    Lean.regularInitAttr.ext.name,
    Lean.builtinInitAttr.ext.name,
    Lean.Elab.macroAttribute.ext.ext.name,
    Lean.Elab.Command.commandElabAttribute.ext.ext.name,
    Lean.Elab.Command.inductiveElabAttr.ext.ext.name,
    Lean.Elab.Term.termElabAttribute.ext.ext.name,
    Lean.Elab.Do.doElemElabAttribute.ext.ext.name,
    Lean.Elab.Do.controlInfoElemAttribute.ext.ext.name,
    Lean.Elab.Term.Quotation.precheckAttribute.ext.ext.name,
    Lean.Elab.Tactic.tacticElabAttribute.ext.ext.name,
    Lean.Elab.Tactic.Grind.grindTacElabAttribute.ext.ext.name,
    Lean.Elab.Tactic.Try.tryTacticElabAttribute.ext.ext.name,
    Lean.Elab.Tactic.Grind.symSimprocElabAttribute.ext.ext.name,
    Lean.Elab.Tactic.Grind.symDischargerElabAttribute.ext.ext.name,
    Lean.Elab.Tactic.Grind.symDSimprocElabAttribute.ext.ext.name,
    Lean.Elab.Tactic.Try.trySuggestionExtension.ext.name,
    Lean.Meta.Simp.simprocExtension.ext.name,
    Lean.Meta.Simp.simprocSEvalExtension.ext.name,
    Lean.Meta.Simp.simprocDeclExt.name,
    Lean.Meta.Tactic.Cbv.cbvSimprocExtension.ext.name,
    Lean.Meta.Tactic.Cbv.cbvSimprocDeclExt.name,
    Lean.Elab.Tactic.VCGen.frameProcExt.ext.name,
    Lean.LibrarySuggestions.librarySuggestionsExt.name,
    Lean.Compiler.LCNF.passManagerExt.name
  ].foldl (init := {}) (·.insert ·)

private def isParserTypedConst (ci : Lean.ConstantInfo) : Bool :=
  match ci.type with
  | .const `Lean.Parser.Parser _
  | .const `Lean.Parser.TrailingParser _
  | .const `Lean.ParserDescr _
  | .const `Lean.TrailingParserDescr _ => true
  | _ => false

private unsafe def extractNamespaceEntriesImpl (arr : Array Lean.EnvExtensionEntry) :
    Array Lean.Name :=
  unsafeCast arr

@[implemented_by extractNamespaceEntriesImpl]
private def extractNamespaceEntries (_arr : Array Lean.EnvExtensionEntry) :
    Array Lean.Name :=
  #[]

private def findNamespacesExtName : IO (Option Lean.Name) := do
  let exts ← Lean.persistentEnvExtensionsRef.get
  let matchesArr := exts.filter fun e => e.name.toString.endsWith ".Lean.namespacesExt"
  if matchesArr.size == 1 then
    return matchesArr[0]?.map (·.name)
  else
    return none

private def readScannedModMeta (modName : Lean.Name) (inServer : Bool)
    (importArts : Lean.NameMap Lean.ImportArtifacts) (opaqueMods : Std.HashSet Lean.Name)
    (nsExtName? : Option Lean.Name) :
    IO ScannedModMeta := do
  let opaqueFallback : ScannedModMeta := {
    loadedOk := false
    isTransparent := false
    isModule := false
    imports := #[]
    namespaces := #[]
  }
  if opaqueMods.contains modName then
    return opaqueFallback
  let loadRes : Except IO.Error ScannedModMeta ← (do
    let oleanParts : Array (Lean.ModuleData × Lean.CompactedRegion) ← match importArts.find? modName with
      | some arts =>
        let files := arts.oleanParts (inServer := inServer)
        if files.isEmpty then
          throw <| IO.userError "missing olean"
        Lean.readModuleDataParts files
      | none =>
        let mFile ← Lean.findOLean modName
        unless ← mFile.pathExists do
          throw <| IO.userError "missing olean"
        let main ← Lean.readModuleData mFile
        if !main.1.isModule then
          pure #[main]
        else
          let sFile := Lean.OLeanLevel.server.adjustFileName mFile
          let pFile := Lean.OLeanLevel.private.adjustFileName mFile
          let mut files := #[mFile]
          if ← sFile.pathExists then files := files.push sFile
          if ← pFile.pathExists then files := files.push pFile
          if files.size == 1 then pure #[main]
          else Lean.readModuleDataParts files
    let some firstPart := oleanParts[0]?
      | return opaqueFallback
    let main : Lean.ModuleData := firstPart.1
    let mut transparent := nsExtName?.isSome
    if transparent then
      for (md, _) in oleanParts do
        for (extName, arr) in md.entries do
          if !arr.isEmpty && opaqueExtNameSet.contains extName then
            transparent := false
            break
        if transparent then
          for ci in md.constants do
            if isParserTypedConst ci || isOpaqueAutoParamConst ci then
              transparent := false
              break
        if !transparent then
          break
    if transparent then
      let irFiles ← match importArts.find? modName with
        | some arts => pure arts.irParts
        | none =>
          let mFile ← Lean.findOLean modName
          let irSigFile := mFile.withExtension "ir.sig"
          let irFile := mFile.withExtension "ir"
          if (← irSigFile.pathExists) && (← irFile.pathExists) then
            pure #[irSigFile, irFile]
          else
            pure #[]
      if !irFiles.isEmpty then
        let irParts ← Lean.readModuleDataParts irFiles
        for (md, _) in irParts do
          for (extName, arr) in md.entries do
            if !arr.isEmpty && opaqueExtNameSet.contains extName then
              transparent := false
              break
          if !transparent then
            break
    let mut nsSet : Std.HashSet Lean.Name := {}
    if transparent then
      if let some nsExtName := nsExtName? then
        for (md, _) in oleanParts do
          for (extName, arr) in md.entries do
            if extName == nsExtName then
              for ns in extractNamespaceEntries arr do
                nsSet := nsSet.insert ns
    let namespaces := nsSet.toArray
    return {
      loadedOk := true
      isTransparent := transparent
      isModule := main.isModule
      imports := main.imports
      namespaces
      : ScannedModMeta
    }).toBaseIO
  match loadRes with
  | .ok mMeta => return mMeta
  | .error _ => return opaqueFallback

private def computeLoadedByKept (kept : Array Lean.Import) (effInServer : Bool)
    (getMeta : Lean.Name → Bool → IO ScannedModMeta) : IO (Std.HashSet Lean.Name) := do
  let mut visited : Std.HashMap Lean.Name Bool := {}
  let mut queue : Array Lean.Name := #[]
  let mut qHead : Nat := 0
  for imp in kept do
    let impAll := imp.importAll
    match visited[imp.module]? with
    | some prevAll =>
      let nextAll := prevAll || impAll
      if nextAll != prevAll then
        visited := visited.insert imp.module nextAll
        queue := queue.push imp.module
    | none =>
      visited := visited.insert imp.module impAll
      queue := queue.push imp.module
  while hQ : qHead < queue.size do
    let m := queue[qHead]
    qHead := qHead + 1
    let some impAll := visited[m]? | continue
    let mMeta ← getMeta m effInServer
    if !mMeta.loadedOk then continue
    for sub in mMeta.imports do
      let subNeedsData := sub.isExported || impAll
      if subNeedsData then
        let subImpAll := impAll && sub.importAll
        match visited[sub.module]? with
        | some prevAll =>
          let nextAll := prevAll || subImpAll
          if nextAll != prevAll then
            visited := visited.insert sub.module nextAll
            queue := queue.push sub.module
        | none =>
          visited := visited.insert sub.module subImpAll
          queue := queue.push sub.module
  return visited.fold (init := ({} : Std.HashSet Lean.Name)) fun acc m _ => acc.insert m

private def maxTransparentExpansionFanout : Nat := 16

private structure FrontierFlags where
  importAll : Bool
  isExported : Bool
  isMeta : Bool
  deriving BEq, Inhabited

private def bitsetOr (dst src : Array UInt64) : Array UInt64 := Id.run do
  let mut out := dst
  for h : i in [:min dst.size src.size] do
    let v := dst[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_left _ _)) |||
      src[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right _ _))
    out := out.set! i v
  return out

private def bitsetSet (bs : Array UInt64) (bit : Nat) : Array UInt64 :=
  let word := bit / 64
  if word < bs.size then
    let mask : UInt64 := (1 : UInt64) <<< (UInt64.ofNat (bit % 64))
    bs.set! word (bs[word]! ||| mask)
  else
    bs

private def bitsetTest (bs : Array UInt64) (bit : Nat) : Bool :=
  let word := bit / 64
  if h : word < bs.size then
    let mask : UInt64 := (1 : UInt64) <<< (UInt64.ofNat (bit % 64))
    (bs[word] &&& mask) != 0
  else
    false

private def scanImportKey (imp : Lean.Import) : String :=
  let flags :=
    (if imp.isMeta then "0" else "1") ++
    (if imp.isExported then "0" else "1") ++
    (if imp.importAll then "0" else "1")
  s!"{flags}:{imp.module}"

private structure TargetExpanded where
  target : OLeanScanTarget
  frontier : Array (Lean.Name × FrontierFlags)
  droppedMods : Array Lean.Name
  hadReduction : Bool

def runScanOLeansMode : IO Unit := do
  let stdin ← IO.getStdin
  let raw ← stdin.readToEnd
  let req : OLeanScanRequest ← match Lean.Json.parse raw >>= Lean.fromJson? with
    | .ok r => pure r
    | .error e => throw <| IO.userError s!"invalid olean scan request JSON: {e}"
  let sysroot ←
    if req.leanSysroot != "" then pure (System.FilePath.mk req.leanSysroot)
    else Lean.findSysroot
  Lean.initSearchPath sysroot (System.SearchPath.parse req.leanPath)
  let nsExtName? ← findNamespacesExtName
  let opaqueMods := req.opaqueModules.foldl (init := ({} : Std.HashSet Lean.Name)) (·.insert ·)
  let metaCacheRef ← IO.mkRef ({} : Std.HashMap (Lean.Name × Bool) ScannedModMeta)
  let getMeta (modName : Lean.Name) (inServer : Bool) : IO ScannedModMeta := do
    let key := (modName, inServer)
    if let some m := (← metaCacheRef.get)[key]? then
      return m
    let m ← readScannedModMeta modName inServer req.importArts opaqueMods nsExtName?
    metaCacheRef.modify (·.insert key m)
    return m
  let mut expandedTargets := Array.emptyWithCapacity req.targets.size
  let mut bitUniverse : Std.HashMap Lean.Name Nat := {}
  for t in req.targets do
    let effInServer := !t.isModule || t.inServer
    let mut reached : Std.HashMap Lean.Name (Bool × Bool × Bool × Bool) := {}
    let mut queue : Array Lean.Name := #[]
    let mut qHead : Nat := 0
    for imp in t.imports do
      let impAll := !t.isModule || imp.importAll
      let isExp := if t.isModule then imp.isExported else true
      let needsData := true
      let needsIRTrans := imp.isMeta
      match reached[imp.module]? with
      | some (oAll, oExp, oData, oIR) =>
        let nAll := oAll || impAll
        let nExp := oExp || isExp
        let nData := oData || needsData
        let nIR := oIR || needsIRTrans
        if nAll != oAll || nExp != oExp || nData != oData || nIR != oIR then
          reached := reached.insert imp.module (nAll, nExp, nData, nIR)
          queue := queue.push imp.module
      | none =>
        reached := reached.insert imp.module (impAll, isExp, needsData, needsIRTrans)
        queue := queue.push imp.module
    let mut frontierMap : Std.HashMap Lean.Name FrontierFlags := {}
    let mut droppedMods : Std.HashSet Lean.Name := {}
    while hQ : qHead < queue.size do
      let m := queue[qHead]
      qHead := qHead + 1
      let some (impAll, isExp, needsData, needsIRTrans) := reached[m]? | continue
      let mMeta ← getMeta m effInServer
      let mut canExpand := mMeta.loadedOk && mMeta.isTransparent &&
        mMeta.imports.size <= maxTransparentExpansionFanout &&
        (!t.isModule || mMeta.isModule)
      if canExpand then
        for sub in mMeta.imports do
          let subNeedsData := needsData && (sub.isExported || impAll)
          let subImpAll := !t.isModule || (impAll && sub.importAll)
          let subNeedsIRTrans := needsIRTrans || (subNeedsData && sub.isMeta)
          let subNeedsIR := subNeedsIRTrans || subImpAll || effInServer
          if !subNeedsData && subNeedsIR then
            canExpand := false
            break
          if t.isModule && subNeedsData then
            let subMeta ← getMeta sub.module effInServer
            if !subMeta.loadedOk || !subMeta.isModule then
              canExpand := false
              break
      if canExpand then
        droppedMods := droppedMods.insert m
        if !bitUniverse.contains m then
          bitUniverse := bitUniverse.insert m bitUniverse.size
        for sub in mMeta.imports do
          let subNeedsData := needsData && (sub.isExported || impAll)
          if subNeedsData then
            let subImpAll := !t.isModule || (impAll && sub.importAll)
            let subIsExp := if t.isModule then isExp && sub.isExported else true
            let subNeedsIRTrans := needsIRTrans || sub.isMeta
            match reached[sub.module]? with
            | some (oAll, oExp, oData, oIR) =>
              let nAll := oAll || subImpAll
              let nExp := oExp || subIsExp
              let nData := oData || subNeedsData
              let nIR := oIR || subNeedsIRTrans
              if nAll != oAll || nExp != oExp || nData != oData || nIR != oIR then
                reached := reached.insert sub.module (nAll, nExp, nData, nIR)
                queue := queue.push sub.module
            | none =>
              reached := reached.insert sub.module (subImpAll, subIsExp, subNeedsData, subNeedsIRTrans)
              queue := queue.push sub.module
      else
        let flags : FrontierFlags := {
          importAll := if t.isModule then impAll else false
          isExported := if t.isModule then isExp else true
          isMeta := needsIRTrans
        }
        frontierMap := match frontierMap[m]? with
          | some prev =>
            frontierMap.insert m {
              importAll := prev.importAll || flags.importAll
              isExported := prev.isExported || flags.isExported
              isMeta := prev.isMeta || flags.isMeta
            }
          | none => frontierMap.insert m flags
        if !bitUniverse.contains m then
          bitUniverse := bitUniverse.insert m bitUniverse.size
    let strictlyDropped := droppedMods.toArray.filter (!frontierMap.contains ·)
    expandedTargets := expandedTargets.push {
      target := t
      frontier := frontierMap.toArray
      droppedMods := strictlyDropped
      hadReduction := !droppedMods.isEmpty
    }
  let numWords := (bitUniverse.size + 63) / 64
  let emptyBits : Array UInt64 := Array.replicate numWords 0
  let reachAllRef ← IO.mkRef ({} : Std.HashMap (Lean.Name × Bool) (Array UInt64))
  let reachPubRef ← IO.mkRef ({} : Std.HashMap (Lean.Name × Bool) (Array UInt64))
  let reachPubMetaRef ← IO.mkRef ({} : Std.HashMap (Lean.Name × Bool) (Array UInt64))
  let visitingRef ← IO.mkRef ({} : Std.HashSet (Lean.Name × Bool))
  let computeReach : (Lean.Name × Bool) → IO (Array UInt64 × Array UInt64 × Array UInt64) := fun rootKey => do
    let mut stack : Array ((Lean.Name × Bool) × Bool) := #[(rootKey, false)]
    while !stack.isEmpty do
      let (curKey, expanded) := stack.back!
      stack := stack.pop
      if (← reachAllRef.get).contains curKey then
        continue
      let (m, inSrv) := curKey
      if expanded then
        let mMeta ← getMeta m inSrv
        let mut rAll := emptyBits
        let mut rPub := emptyBits
        let mut rPubMeta := emptyBits
        let allMap ← reachAllRef.get
        let pubMap ← reachPubRef.get
        let pubMetaMap ← reachPubMetaRef.get
        for sub in mMeta.imports do
          let subKey := (sub.module, inSrv)
          if let some bit := bitUniverse[sub.module]? then
            rAll := bitsetSet rAll bit
            if sub.isExported then
              rPub := bitsetSet rPub bit
              if sub.isMeta then
                rPubMeta := bitsetSet rPubMeta bit
          if let some subAll := allMap[subKey]? then
            rAll := bitsetOr rAll subAll
          if sub.isExported then
            if let some subPub := pubMap[subKey]? then
              rPub := bitsetOr rPub subPub
              if sub.isMeta then
                rPubMeta := bitsetOr rPubMeta subPub
            if let some subPubMeta := pubMetaMap[subKey]? then
              rPubMeta := bitsetOr rPubMeta subPubMeta
        reachAllRef.modify (·.insert curKey rAll)
        reachPubRef.modify (·.insert curKey rPub)
        reachPubMetaRef.modify (·.insert curKey rPubMeta)
        visitingRef.modify (·.erase curKey)
      else if !(← visitingRef.get).contains curKey then
        visitingRef.modify (·.insert curKey)
        stack := stack.push (curKey, true)
        let mMeta ← getMeta m inSrv
        for sub in mMeta.imports do
          let subKey := (sub.module, inSrv)
          if !(← reachAllRef.get).contains subKey && !(← visitingRef.get).contains subKey then
            stack := stack.push (subKey, false)
    let rAll := (← reachAllRef.get)[rootKey]?.getD emptyBits
    let rPub := (← reachPubRef.get)[rootKey]?.getD emptyBits
    let rPubMeta := (← reachPubMetaRef.get)[rootKey]?.getD emptyBits
    return (rAll, rPub, rPubMeta)
  let mut prunedPerTarget : Array (TargetExpanded × Array Lean.Import × Array Lean.Name) :=
    Array.emptyWithCapacity expandedTargets.size
  let mut freqMap : Std.HashMap String Nat := {}
  for et in expandedTargets do
    let isMod := et.target.isModule
    let effInServer := !isMod || et.target.inServer
    let mut reachTriples :
        Array (Lean.Name × FrontierFlags × Array UInt64 × Array UInt64 × Array UInt64) :=
      Array.emptyWithCapacity et.frontier.size
    for (m, fl) in et.frontier do
      let (rAll, rPub, rPubMeta) ← computeReach (m, effInServer)
      reachTriples := reachTriples.push (m, fl, rAll, rPub, rPubMeta)
    let mut kept : Array Lean.Import := #[]
    let mut keptReach := emptyBits
    for (m, fl, rAll, _, _) in reachTriples do
      let dominated := match bitUniverse[m]? with
        | none => false
        | some bit =>
          reachTriples.any fun (other, oFl, oAll, oPub, oPubMeta) =>
            other != m &&
              if !isMod then
                bitsetTest oAll bit
              else
                !fl.importAll && (!fl.isExported || oFl.isExported) &&
                  (((!fl.isMeta || oFl.isMeta) && bitsetTest oPub bit) ||
                    bitsetTest oPubMeta bit)
      unless dominated do
        let imp : Lean.Import := {
          module := m
          isExported := fl.isExported
          isMeta := fl.isMeta
          importAll := fl.importAll
        }
        kept := kept.push imp
        if !isMod then
          keptReach := bitsetOr keptReach rAll
        let k := scanImportKey imp
        freqMap := freqMap.insert k ((freqMap[k]?.getD 0) + 1)
    let loadedByKept? : Option (Std.HashSet Lean.Name) ←
      if isMod && !et.droppedMods.isEmpty then
        some <$> computeLoadedByKept kept effInServer getMeta
      else
        pure none
    let mut trulyOmittedNs : Std.HashSet Lean.Name := {}
    for dm in et.droppedMods do
      let stillLoaded := match loadedByKept? with
        | some loadedSet => loadedSet.contains dm
        | none =>
          match bitUniverse[dm]? with
          | some bit => bitsetTest keptReach bit
          | none => false
      unless stillLoaded do
        let mMeta ← getMeta dm effInServer
        for ns in mMeta.namespaces do
          trulyOmittedNs := trulyOmittedNs.insert ns
    prunedPerTarget := prunedPerTarget.push (et, kept, trulyOmittedNs.toArray)
  let mut nsTable : Array Lean.Name := #[]
  let mut nsToId : Std.HashMap Lean.Name Nat := {}
  let mut results : Array OLeanScanTargetResult := Array.emptyWithCapacity prunedPerTarget.size
  for (et, kept, omittedNs) in prunedPerTarget do
    let sortedKept := kept.qsort fun a b =>
      let fa := freqMap[scanImportKey a]?.getD 0
      let fb := freqMap[scanImportKey b]?.getD 0
      if fa != fb then fa > fb
      else if a.module != b.module then Lean.Name.lt a.module b.module
      else scanImportKey a < scanImportKey b
    let changed := et.hadReduction || sortedKept != et.target.imports
    let reducedImports? := if changed then some sortedKept else none
    let mut nsIds : Array Nat := Array.emptyWithCapacity omittedNs.size
    if changed then
      for ns in omittedNs do
        match nsToId[ns]? with
        | some id => nsIds := nsIds.push id
        | none =>
          let id := nsTable.size
          nsTable := nsTable.push ns
          nsToId := nsToId.insert ns id
          nsIds := nsIds.push id
    results := results.push {
      idx := et.target.idx
      reducedImports?
      droppedNamespaceIds := nsIds
    }
  let resp : OLeanScanResponse := { namespaces := nsTable, results }
  IO.println (Lean.toJson resp).compress

end NoComments.Runner
