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

private def buildScopedParserPrefixes (env : Lean.Environment) : Std.HashSet Lean.Name :=
  let stack := Lean.Parser.parserExtension.ext.getState env
  stack.scopedEntries.map.fold (init := {}) fun acc ns _ =>
    insertNamePrefixes acc ns

private def onlyLeanElabBuiltinEntries {γ : Type}
    (entries : List (Lean.KeyedDeclsAttribute.AttributeEntry γ)) : Bool :=
  entries.all fun e => e.isBuiltin && (`Lean.Elab).isPrefixOf e.declName

private def fastPathCommandsUnhooked (env : Lean.Environment) : Bool :=
  let checkedKinds : Array Lean.SyntaxNodeKind := #[
    ``Lean.Parser.Command.declaration,
    ``Lean.Parser.Command.«in»,
    ``Lean.Parser.Command.«variable»,
    ``Lean.Parser.Command.include,
    ``Lean.Parser.Command.omit,
    ``Lean.Parser.Command.moduleDoc,
    ``Lean.Parser.Command.«open»
  ]
  checkedKinds.all fun k =>
    onlyLeanElabBuiltinEntries (Lean.Elab.macroAttribute.getEntries env k) &&
      onlyLeanElabBuiltinEntries (Lean.Elab.Command.commandElabAttribute.getEntries env k)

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
  | `trans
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

private def canonicalBuiltinDerivingClass? (n : Lean.Name) : Option Lean.Name :=
  match n with
  | `Repr => some `Repr
  | `BEq => some `BEq
  | `DecidableEq => some `DecidableEq
  | `Inhabited => some `Inhabited
  | `Hashable => some ``Hashable
  | `Ord => some `Ord
  | `Nonempty => some `Nonempty
  | `ReflBEq => some ``ReflBEq
  | `LawfulBEq => some ``LawfulBEq
  | `TypeName => some ``TypeName
  | `SizeOf => some `SizeOf
  | `ToJson | `Lean.ToJson => some ``Lean.ToJson
  | `FromJson | `Lean.FromJson => some ``Lean.FromJson
  | `ToExpr | `Lean.ToExpr => some ``Lean.ToExpr
  | _ => none

private def isClosedSyntaxInertDerivingClass (clsStx : Lean.Syntax)
    (handlers : Lean.NameMap (List Lean.Elab.DerivingHandler)) : Bool :=
  if clsStx.getKind != ``Lean.Parser.Command.derivingClass || clsStx.getNumArgs < 2 then
    false
  else if !clsStx[1].isIdent then
    false
  else
    match canonicalBuiltinDerivingClass? clsStx[1].getId.eraseMacroScopes with
    | none => false
    | some canonical =>
      match handlers.find? canonical with
      | none => true
      | some hs => hs.length <= 1

private partial def allAttrsAndDerivingInert (stx : Lean.Syntax)
    (handlers : Lean.NameMap (List Lean.Elab.DerivingHandler)) : Bool :=
  match stx with
  | .node _ k args =>
    if k == ``Lean.Parser.Term.attrInstance then
      isClosedSyntaxInertAttr stx
    else if k == ``Lean.Parser.Command.derivingClass then
      isClosedSyntaxInertDerivingClass stx handlers
    else
      args.all (allAttrsAndDerivingInert · handlers)
  | _ => true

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

private def isClosedSyntaxInertDecl (cmd : Lean.Syntax)
    (handlers : Lean.NameMap (List Lean.Elab.DerivingHandler)) : Bool :=
  cmd.getKind == ``Lean.Parser.Command.declaration &&
    cmd.getNumArgs == 2 &&
    cmd[0].getKind == ``Lean.Parser.Command.declModifiers &&
    isClosedSyntaxInertDeclInnerKind cmd[1].getKind &&
    allAttrsAndDerivingInert cmd handlers

private def isPlainMarkdownModuleDoc (cmd : Lean.Syntax) : Bool :=
  cmd.getKind == ``Lean.Parser.Command.moduleDoc &&
    cmd.getNumArgs >= 2 &&
    cmd[1].getKind == ``Lean.Parser.Command.commentBody

private def resolveDroppedNamespaceUsingScope? (dropped : Std.HashSet Lean.Name)
    (n currNs : Lean.Name) : Option Lean.Name :=
  match currNs with
  | .str p _ =>
    if dropped.contains (currNs ++ n) then some (currNs ++ n)
    else resolveDroppedNamespaceUsingScope? dropped n p
  | .anonymous =>
    let n := n.replacePrefix `_root_ .anonymous
    if dropped.contains n then some n else none
  | _ => none

private def resolveDroppedNamespaceUsingOpenDecls (dropped : Std.HashSet Lean.Name)
    (n : Lean.Name) : List Lean.OpenDecl → List Lean.Name
  | [] => []
  | Lean.OpenDecl.simple ns exs :: ds =>
    if dropped.contains (ns ++ n) && !exs.contains n then
      (ns ++ n) :: resolveDroppedNamespaceUsingOpenDecls dropped n ds
    else
      resolveDroppedNamespaceUsingOpenDecls dropped n ds
  | _ :: ds => resolveDroppedNamespaceUsingOpenDecls dropped n ds

private def resolveDroppedNamespace (dropped : Std.HashSet Lean.Name)
    (currNs : Lean.Name) (openDecls : List Lean.OpenDecl) (id : Lean.Name) : List Lean.Name :=
  match resolveDroppedNamespaceUsingScope? dropped id currNs with
  | some ns => ns :: resolveDroppedNamespaceUsingOpenDecls dropped id openDecls
  | none => resolveDroppedNamespaceUsingOpenDecls dropped id openDecls

private def checkInPrefixOpenSafe (env : Lean.Environment) (currNs : Lean.Name)
    (openDecls : List Lean.OpenDecl) (dropped : Std.HashSet Lean.Name)
    (scopedPrefixes : Std.HashSet Lean.Name) (openCmd : Lean.Syntax) : Bool := Id.run do
  if openCmd.getKind != ``Lean.Parser.Command.«open» || openCmd.getNumArgs < 2 then
    return false
  let decl := openCmd[1]
  let dk := decl.getKind
  let mut curOpen := openDecls
  if dk == ``Lean.Parser.Command.openSimple then
    if decl.getNumArgs < 1 then return false
    for idStx in decl[0].getArgs do
      if !idStx.isIdent then return false
      let id := idStx.getId.eraseMacroScopes
      let inEnv := Lean.ResolveName.resolveNamespace env currNs curOpen id
      if !inEnv.isEmpty then
        for ns in inEnv do
          curOpen := Lean.OpenDecl.simple ns [] :: curOpen
      else
        let inDropped := resolveDroppedNamespace dropped currNs curOpen id
        if inDropped.isEmpty then return false
        if inDropped.any scopedPrefixes.contains then return false
        for ns in inDropped do
          curOpen := Lean.OpenDecl.simple ns [] :: curOpen
    return true
  else if dk == ``Lean.Parser.Command.openScoped then
    if decl.getNumArgs < 2 then return false
    for idStx in decl[1].getArgs do
      if !idStx.isIdent then return false
      let id := idStx.getId.eraseMacroScopes
      let inEnv := Lean.ResolveName.resolveNamespace env currNs curOpen id
      if inEnv.isEmpty then
        let inDropped := resolveDroppedNamespace dropped currNs curOpen id
        if inDropped.isEmpty then return false
        if inDropped.any scopedPrefixes.contains then return false
    return true
  else if dk == ``Lean.Parser.Command.openOnly || dk == ``Lean.Parser.Command.openRenaming then
    if decl.getNumArgs < 1 || !decl[0].isIdent then return false
    let id := decl[0].getId.eraseMacroScopes
    let inEnv := Lean.ResolveName.resolveNamespace env currNs curOpen id
    if !inEnv.isEmpty then return true
    let inDropped := resolveDroppedNamespace dropped currNs curOpen id
    return !inDropped.isEmpty
  else if dk == ``Lean.Parser.Command.openHiding then
    if decl.getNumArgs < 1 || !decl[0].isIdent then return false
    let id := decl[0].getId.eraseMacroScopes
    let inEnv := Lean.ResolveName.resolveNamespace env currNs curOpen id
    if inEnv.length == 1 then return true
    if !inEnv.isEmpty then return false
    let inDropped := resolveDroppedNamespace dropped currNs curOpen id
    return inDropped.length == 1 && !inDropped.any scopedPrefixes.contains
  else
    return false

private def isSetOptionValueCompatible (valStx : Lean.Syntax) (defVal : Lean.DataValue) : Bool :=
  match defVal with
  | .ofBool _ =>
    match valStx with
    | .atom _ "true" | .atom _ "false" => true
    | _ => false
  | .ofNat _ => valStx.isNatLit?.isSome
  | .ofString _ => valStx.isStrLit?.isSome
  | _ => false

private def isDeclWithoutVersoDoc (cmd : Lean.Syntax) (versoDocs : Bool) : Bool :=
  !versoDocs || cmd.getNumArgs < 1 || cmd[0].getNumArgs < 1 || cmd[0][0].isNone

private partial def isClosedSyntaxInertInCmd (cmd : Lean.Syntax)
    (env : Lean.Environment) (opts : Lean.Options) (currNs : Lean.Name)
    (openDecls : List Lean.OpenDecl)
    (dropped : Std.HashSet Lean.Name) (scopedPrefixes : Std.HashSet Lean.Name)
    (handlers : Lean.NameMap (List Lean.Elab.DerivingHandler))
    (optionDecls : Lean.OptionDecls) : Bool :=
  let versoDocs := opts.getBool `doc.verso false
  if (isClosedSyntaxInertDecl cmd handlers && isDeclWithoutVersoDoc cmd versoDocs) ||
      isPlainMarkdownModuleDoc cmd then
    true
  else if cmd.getKind == ``Lean.Parser.Command.«in» && cmd.getNumArgs >= 3 then
    let lhs := cmd[0]
    let rhs := cmd[2]
    let lk := lhs.getKind
    let (lhsOk, nextOpts) :=
      if lk == ``Lean.Parser.Command.«open» then
        (checkInPrefixOpenSafe env currNs openDecls dropped scopedPrefixes lhs, opts)
      else if lk == ``Lean.Parser.Command.«set_option» then
        if lhs.getNumArgs >= 4 && lhs[1].isIdent then
          let optName := lhs[1].getId.eraseMacroScopes
          match optionDecls.find? optName with
          | some decl =>
            if isSetOptionValueCompatible lhs[3] decl.defValue then
              let nextOpts :=
                if optName == `doc.verso then
                  match lhs[3] with
                  | .atom _ "true" => opts.setBool `doc.verso true
                  | .atom _ "false" => opts.setBool `doc.verso false
                  | _ => opts
                else opts
              (true, nextOpts)
            else
              (false, opts)
          | none => (false, opts)
        else
          (false, opts)
      else
        (lk == ``Lean.Parser.Command.«variable» ||
          lk == ``Lean.Parser.Command.include ||
          lk == ``Lean.Parser.Command.omit ||
          lk == ``Lean.Parser.Command.«universe», opts)
    lhsOk && isClosedSyntaxInertInCmd rhs env nextOpts currNs openDecls dropped scopedPrefixes
      handlers optionDecls
  else
    false

private def applyReducedOpen (openCmd : Lean.Syntax) (dropped : Std.HashSet Lean.Name)
    (scopedPrefixes : Std.HashSet Lean.Name) : Lean.Elab.Frontend.FrontendM Bool := do
  if openCmd.getKind != ``Lean.Parser.Command.«open» || openCmd.getNumArgs < 2 then
    return false
  let decl := openCmd[1]
  let dk := decl.getKind
  Lean.Elab.Frontend.runCommandElabM do
    let env ← Lean.getEnv
    let scope ← Lean.Elab.Command.getScope
    let currNs := scope.currNamespace
    let mut curOpen := scope.openDecls
    if dk == ``Lean.Parser.Command.openSimple then
      if decl.getNumArgs < 1 then return false
      let mut toActivate : Array Lean.Name := #[]
      for idStx in decl[0].getArgs do
        if !idStx.isIdent then return false
        let id := idStx.getId.eraseMacroScopes
        let inEnv := Lean.ResolveName.resolveNamespace env currNs curOpen id
        if !inEnv.isEmpty then
          for ns in inEnv do
            curOpen := Lean.OpenDecl.simple ns [] :: curOpen
            toActivate := toActivate.push ns
        else
          let inDropped := resolveDroppedNamespace dropped currNs curOpen id
          if inDropped.isEmpty || inDropped.any scopedPrefixes.contains then
            return false
          for ns in inDropped do
            curOpen := Lean.OpenDecl.simple ns [] :: curOpen
      Lean.Elab.Command.modifyScope fun sc => { sc with openDecls := curOpen }
      for ns in toActivate do
        Lean.activateScoped ns
      return true
    else if dk == ``Lean.Parser.Command.openScoped then
      if decl.getNumArgs < 2 then return false
      let mut toActivate : Array Lean.Name := #[]
      for idStx in decl[1].getArgs do
        if !idStx.isIdent then return false
        let id := idStx.getId.eraseMacroScopes
        let inEnv := Lean.ResolveName.resolveNamespace env currNs curOpen id
        if !inEnv.isEmpty then
          for ns in inEnv do
            toActivate := toActivate.push ns
        else
          let inDropped := resolveDroppedNamespace dropped currNs curOpen id
          if inDropped.isEmpty || inDropped.any scopedPrefixes.contains then
            return false
      for ns in toActivate do
        Lean.activateScoped ns
      return true
    else if dk == ``Lean.Parser.Command.openOnly || dk == ``Lean.Parser.Command.openRenaming then
      if decl.getNumArgs < 1 || !decl[0].isIdent then return false
      let id := decl[0].getId.eraseMacroScopes
      let inEnv := Lean.ResolveName.resolveNamespace env currNs curOpen id
      if !inEnv.isEmpty then
        return false
      let inDropped := resolveDroppedNamespace dropped currNs curOpen id
      return !inDropped.isEmpty
    else if dk == ``Lean.Parser.Command.openHiding then
      if decl.getNumArgs < 3 || !decl[0].isIdent then return false
      let id := decl[0].getId.eraseMacroScopes
      let inEnv := Lean.ResolveName.resolveNamespace env currNs curOpen id
      if !inEnv.isEmpty then
        return false
      let inDropped := resolveDroppedNamespace dropped currNs curOpen id
      match inDropped with
      | [ns] =>
        if scopedPrefixes.contains ns then return false
        let exs := decl[2].getArgs.map (·.getId) |>.toList
        Lean.Elab.Command.modifyScope fun sc =>
          { sc with openDecls := Lean.OpenDecl.simple ns exs :: sc.openDecls }
        return true
      | _ => return false
    else
      return false

private inductive FastCollectResult where
  | ok (ranges : Array Core.CommandRange)
  | fallbackFull

private partial def collectFrontendCommandsFast (inputCtx : Lean.Parser.InputContext)
    (usedReducedEnv : Bool) (dropped : Std.HashSet Lean.Name)
    (scopedPrefixes : Std.HashSet Lean.Name)
    (handlers : Lean.NameMap (List Lean.Elab.DerivingHandler))
    (optionDecls : Lean.OptionDecls)
    (skippedAnyDecl : Bool) (acc : Array Core.CommandRange) :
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
  let versoDocs := scope.opts.getBool `doc.verso false
  if (isClosedSyntaxInertDecl cmd handlers && isDeclWithoutVersoDoc cmd versoDocs) ||
      isPlainMarkdownModuleDoc cmd ||
      k == ``Lean.Parser.Command.«variable» ||
      k == ``Lean.Parser.Command.include ||
      k == ``Lean.Parser.Command.omit ||
      (k == ``Lean.Parser.Command.«in» &&
        isClosedSyntaxInertInCmd cmd stBefore.commandState.env scope.opts scope.currNamespace
          scope.openDecls dropped scopedPrefixes handlers optionDecls) then
    collectFrontendCommandsFast inputCtx usedReducedEnv dropped scopedPrefixes handlers optionDecls
      true acc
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
    collectFrontendCommandsFast inputCtx usedReducedEnv dropped scopedPrefixes handlers optionDecls
      skippedAnyDecl acc
  else if k == ``Lean.Parser.Command.«open» then
    let savedCmdState := (← get).commandState
    Lean.Elab.Frontend.elabCommandAtFrontend cmd
    let stAfter ← get
    let hasErr := stAfter.commandState.messages.hasErrors ||
      (collectSnapshotErrors stAfter.commandState.snapshotTasks {}).hasErrors
    unless stAfter.commandState.snapshotTasks.isEmpty do
      modify fun s => { s with commandState := { s.commandState with snapshotTasks := #[] } }
    if !hasErr then
      collectFrontendCommandsFast inputCtx usedReducedEnv dropped scopedPrefixes handlers optionDecls
        skippedAnyDecl acc
    else if usedReducedEnv then
      modify fun s => { s with commandState := savedCmdState }
      let ok ← applyReducedOpen cmd dropped scopedPrefixes
      if ok then
        collectFrontendCommandsFast inputCtx usedReducedEnv dropped scopedPrefixes handlers optionDecls
          true acc
      else
        return .fallbackFull
    else
      return .fallbackFull
  else
    if usedReducedEnv || skippedAnyDecl then
      return .fallbackFull
    Lean.Elab.Frontend.elabCommandAtFrontend cmd
    let stAfter ← get
    let hasErr := stAfter.commandState.messages.hasErrors ||
      (collectSnapshotErrors stAfter.commandState.snapshotTasks {}).hasErrors
    unless stAfter.commandState.snapshotTasks.isEmpty do
      modify fun s => { s with commandState := { s.commandState with snapshotTasks := #[] } }
    if hasErr then
      return .fallbackFull
    collectFrontendCommandsFast inputCtx usedReducedEnv dropped scopedPrefixes handlers optionDecls
      skippedAnyDecl acc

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

private structure BoundWorkerState where
  procKey : ProcessRuntimeKey
  lastKey : HeaderCacheKey
  lastEnv : Lean.Environment
  lastArtChecks : Array (Lean.Name × Option (Array (Array System.FilePath)))
  lastScopedPrefixes : Std.HashSet Lean.Name
  lastFastPathSafe : Bool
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
  scopedPrefixes : Std.HashSet Lean.Name
  fastPathSafe : Bool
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
    if st.lastKey == cacheKey && matchesArtChecks req.setup.importArts st.lastArtChecks then
      return {
        env := st.lastEnv
        scopedPrefixes := st.lastScopedPrefixes
        fastPathSafe := st.lastFastPathSafe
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
          scopedPrefixes := {}
          fastPathSafe := false
          headerMsgs
          nextBinding := .unbound
          deltaPrivateBytes := 0
          deltaTotalBytes := 0
          reusedEnv := false
          retryFresh := true
        }
      | .loaded nextEnv nextPrefixes deltaPrivBytes deltaTotalBytes =>
        let nextRuntimeOnly := recordRuntimeOnlyMods isModule inServer nextEnv runtimeOnlyMods
        let scopedPrefixes := buildScopedParserPrefixes nextEnv
        let fastPathSafe := fastPathCommandsUnhooked nextEnv
        let nextState : BoundWorkerState := {
          procKey := boundProcKey
          lastKey := cacheKey
          lastEnv := nextEnv
          lastArtChecks := mkEnvArtChecks nextEnv req.setup.importArts
          lastScopedPrefixes := scopedPrefixes
          lastFastPathSafe := fastPathSafe
          prefixes := nextPrefixes
          runtimeOnlyMods := nextRuntimeOnly
        }
        return {
          env := nextEnv
          scopedPrefixes
          fastPathSafe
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
        scopedPrefixes := {}
        fastPathSafe := false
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
        let scopedPrefixes := buildScopedParserPrefixes env
        let fastPathSafe := fastPathCommandsUnhooked env
        let nextBinding :=
          if isLoop then
            .bound {
              procKey := cacheKey.procKey
              lastKey := cacheKey
              lastEnv := env
              lastArtChecks := mkEnvArtChecks env req.setup.importArts
              lastScopedPrefixes := scopedPrefixes
              lastFastPathSafe := fastPathSafe
              prefixes := nextPrefixes
              runtimeOnlyMods := recordRuntimeOnlyMods isModule inServer env {}
            }
          else
            .oneShot
        return {
          env
          scopedPrefixes
          fastPathSafe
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
        scopedPrefixes := {}
        fastPathSafe := false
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
      nextBinding := .unbound
      deltaPrivateBytes := 0
      deltaTotalBytes := 0
      reusedEnv := false
      retryFresh := true
      fallbackFull := false
    }
  if fastPath && (loaded.headerMsgs.hasErrors || !loaded.fastPathSafe) then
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
      let droppedSet := droppedNamespaces.foldl (init := ({} : Std.HashSet Lean.Name)) (·.insert ·)
      let handlers ← Lean.Elab.derivingHandlersRef.get
      let optionDecls ← Lean.getOptionDecls
      let (fastRes, st) ←
        ((collectFrontendCommandsFast inputCtx usedReducedEnv droppedSet loaded.scopedPrefixes
          handlers optionDecls false #[initialRange]).run { inputCtx }).run initFrontendState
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
    Lean.regularInitAttr.ext.name,
    Lean.builtinInitAttr.ext.name,
    Lean.Elab.macroAttribute.ext.ext.name,
    Lean.Elab.Command.commandElabAttribute.ext.ext.name,
    Lean.Elab.Term.termElabAttribute.ext.ext.name,
    Lean.Elab.Tactic.tacticElabAttribute.ext.ext.name
  ].foldl (init := {}) (·.insert ·)

private def isParserTypedConst (ci : Lean.ConstantInfo) : Bool :=
  match ci.type with
  | .const `Lean.Parser.Parser _
  | .const `Lean.Parser.TrailingParser _
  | .const `Lean.ParserDescr _
  | .const `Lean.TrailingParserDescr _ => true
  | _ => false

private def isAuxDeclSuffix (s : String) : Bool :=
  s.startsWith "_" ||
  s.startsWith "eq_" ||
  s.startsWith "match_" ||
  s.startsWith "proof_" ||
  s.startsWith "induct" ||
  s.startsWith "fun_cases" ||
  s == "ctorIdx" ||
  s == "rec" ||
  s == "recOn" ||
  s == "casesOn" ||
  s == "noConfusion" ||
  s == "noConfusionType" ||
  s == "below" ||
  s == "brecOn" ||
  s == "binductionOn" ||
  s == "inj" ||
  s == "injEq" ||
  s == "sizeOf_spec" ||
  s == "mk"

private def extractConstNamespaces (constNames : Array Lean.Name) : Array Lean.Name := Id.run do
  let mut nsSet : Std.HashSet Lean.Name := {}
  for n in constNames do
    if !Lean.isPrivateName n then
      match n with
      | .str p s =>
        if !p.isAnonymous && !(`_private).isPrefixOf p && !isAuxDeclSuffix s then
          nsSet := insertNamePrefixes nsSet p
      | _ => pure ()
  return nsSet.toArray

private def readScannedModMeta (modName : Lean.Name) (inServer : Bool)
    (importArts : Lean.NameMap Lean.ImportArtifacts) (opaqueMods : Std.HashSet Lean.Name) :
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
    let mut transparent := true
    for (md, _) in oleanParts do
      for (extName, arr) in md.entries do
        if !arr.isEmpty && opaqueExtNameSet.contains extName then
          transparent := false
          break
      if transparent then
        for ci in md.constants do
          if isParserTypedConst ci then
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
            if !arr.isEmpty &&
                (extName == Lean.regularInitAttr.ext.name || extName == Lean.builtinInitAttr.ext.name) then
              transparent := false
              break
          if !transparent then
            break
    let mut nsSet : Std.HashSet Lean.Name := {}
    if transparent then
      for (md, _) in oleanParts do
        for ns in extractConstNamespaces md.constNames do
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
  let opaqueMods := req.opaqueModules.foldl (init := ({} : Std.HashSet Lean.Name)) (·.insert ·)
  let metaCacheRef ← IO.mkRef ({} : Std.HashMap (Lean.Name × Bool) ScannedModMeta)
  let getMeta (modName : Lean.Name) (inServer : Bool) : IO ScannedModMeta := do
    let key := (modName, inServer)
    if let some m := (← metaCacheRef.get)[key]? then
      return m
    let m ← readScannedModMeta modName inServer req.importArts opaqueMods
    metaCacheRef.modify (·.insert key m)
    return m
  let mut expandedTargets := Array.emptyWithCapacity req.targets.size
  let mut bitUniverse : Std.HashMap Lean.Name Nat := {}
  for t in req.targets do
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
      let mMeta ← getMeta m t.inServer
      let mut canExpand := mMeta.loadedOk && mMeta.isTransparent &&
        mMeta.imports.size <= maxTransparentExpansionFanout &&
        (!t.isModule || mMeta.isModule)
      if canExpand then
        for sub in mMeta.imports do
          let subNeedsData := needsData && (sub.isExported || impAll)
          let subImpAll := !t.isModule || (impAll && sub.importAll)
          let subNeedsIRTrans := needsIRTrans || (subNeedsData && sub.isMeta)
          let subNeedsIR := subNeedsIRTrans || subImpAll || (!t.isModule || t.inServer)
          if !subNeedsData && subNeedsIR then
            canExpand := false
            break
          if t.isModule && subNeedsData then
            let subMeta ← getMeta sub.module t.inServer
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
    let inSrv := et.target.inServer
    let isMod := et.target.isModule
    let mut reachTriples :
        Array (Lean.Name × FrontierFlags × Array UInt64 × Array UInt64 × Array UInt64) :=
      Array.emptyWithCapacity et.frontier.size
    for (m, fl) in et.frontier do
      let (rAll, rPub, rPubMeta) ← computeReach (m, inSrv)
      reachTriples := reachTriples.push (m, fl, rAll, rPub, rPubMeta)
    let mut kept : Array Lean.Import := #[]
    let mut keptReach := emptyBits
    for (m, fl, rAll, rPub, _) in reachTriples do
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
        keptReach := bitsetOr keptReach (if !isMod || fl.importAll then rAll else rPub)
        let k := scanImportKey imp
        freqMap := freqMap.insert k ((freqMap[k]?.getD 0) + 1)
    let mut trulyOmittedNs : Std.HashSet Lean.Name := {}
    for dm in et.droppedMods do
      let stillLoaded := match bitUniverse[dm]? with
        | some bit => bitsetTest keptReach bit
        | none => false
      unless stillLoaded do
        let mMeta ← getMeta dm inSrv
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
