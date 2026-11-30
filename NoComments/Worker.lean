import Lean
import Lake.DSL.Extensions
import Lake.Load.Lean.Elab
import Std.Sync.Mutex
import NoComments.Core
import NoComments.Runner
import NoComments.LakeEnv
import NoComments.RatchetCore

namespace NoComments.Worker

open NoComments

private def coreSource : String := include_str "Core.lean"
private def runnerSource : String := include_str "Runner.lean"

private def prepareLakeEnv (req : Runner.WorkerRequest) (resolvedFile : System.FilePath)
    (mainModule : Lean.Name) (env : Lean.Environment) : Lean.Environment :=
  let explicitPkgDir? : Option System.FilePath :=
    match req.lakePkgDir? with
    | some dir => if !dir.isEmpty then some (System.FilePath.mk dir) else none
    | none => none
  let pkgDir? : Option System.FilePath :=
    match explicitPkgDir? with
    | some pkgDir => some pkgDir
    | none =>
      if mainModule == Lake.configModuleName && req.setup.plugins.any Runner.isLakeSharedPlugin then
        resolvedFile.parent
      else
        none
  match pkgDir? with
  | some pkgDir => Lake.dirExt.setState env (some pkgDir)
  | none => env

def runWorkerMode : IO Unit :=
  Runner.runWorkerMode prepareLakeEnv

def runWorkerLoopMode : IO Unit :=
  Runner.runWorkerLoopMode prepareLakeEnv

private def needsSharedLeanWorker (target : LakeEnv.WorkerTargetSetup) : Bool :=
  !target.setup.dynlibs.isEmpty || target.setup.plugins.any (!Runner.isLakeSharedPlugin ·)

private def toRunnerRequest (target : LakeEnv.WorkerTargetSetup) (stripLakePlugin : Bool) :
    Runner.WorkerRequest := {
  relPath := target.relPath
  absFile := target.absFile
  leanPath := target.leanPath
  leanSysroot := target.leanSysroot
  setup := target.setup
  stripLakePlugin
  lakePkgDir? := target.lakePkgDir?
}

private def leanExeForSysroot (sysroot : String) : String :=
  if sysroot == "" then "lean"
  else (System.FilePath.mk sysroot / "bin" / "lean").toString

private def prepareSharedLeanRunner (stageDir : System.FilePath) (sysroot : String) : IO System.FilePath := do
  let modDir := stageDir / "NoComments"
  IO.FS.createDirAll modDir
  let coreLean := modDir / "Core.lean"
  let runnerLean := modDir / "Runner.lean"
  let entryLean := stageDir / "RunnerEntry.lean"
  IO.FS.writeFile coreLean coreSource
  IO.FS.writeFile runnerLean runnerSource
  IO.FS.writeFile entryLean "import NoComments.Runner\n\ndef main : IO Unit := NoComments.Runner.runWorkerLoopMode\n"
  let leanCmd := leanExeForSysroot sysroot
  let coreOut ← IO.Process.output {
    cmd := leanCmd
    args := #["-o", "NoComments/Core.olean", "NoComments/Core.lean"]
    cwd := some stageDir
  }
  if coreOut.exitCode != 0 then
    throw <| IO.userError s!"failed to stage NoComments.Core: {coreOut.stderr.trimAscii.toString}{coreOut.stdout}"
  let runnerOut ← IO.Process.output {
    cmd := leanCmd
    args := #["-o", "NoComments/Runner.olean", "NoComments/Runner.lean"]
    cwd := some stageDir
    env := #[("LEAN_PATH", some stageDir.toString)]
  }
  if runnerOut.exitCode != 0 then
    throw <| IO.userError s!"failed to stage NoComments.Runner: {runnerOut.stderr.trimAscii.toString}{runnerOut.stdout}"
  return entryLean

def parseWorkerStdout (file raw : String) : Except String (Array Core.Comment) := do
  let mut comments : Array Core.Comment := #[]
  for rawLine in raw.splitOn "\n" do
    let line := if rawLine.endsWith "\r" then (rawLine.dropEnd 1).toString else rawLine
    if line != "" then
      match line.splitOn " " with
      | [fp, kind, startStr, endStr] =>
        unless Core.isFingerprint fp do
          throw s!"malformed worker output for {file}: invalid fingerprint '{fp}'"
        unless Core.commentKinds.contains kind do
          throw s!"malformed worker output for {file}: invalid comment kind '{kind}'"
        let some startLine := startStr.toNat?
          | throw s!"malformed worker output for {file}: invalid startLine '{startStr}'"
        let some endLine := endStr.toNat?
          | throw s!"malformed worker output for {file}: invalid endLine '{endStr}'"
        if startLine == 0 || endLine < startLine then
          throw s!"malformed worker output for {file}: invalid line range {startLine}..{endLine}"
        comments := comments.push { kind, startLine, endLine, fingerprint := fp }
      | _ =>
        throw s!"malformed worker output line for {file}: '{line}'"
  return comments

private def validateWireComments (file : String) (raw : Array Runner.WireComment) :
    Except String (Array Core.Comment) := do
  let mut comments := Array.emptyWithCapacity raw.size
  for c in raw do
    unless Core.isFingerprint c.fingerprint do
      throw s!"malformed worker output for {file}: invalid fingerprint '{c.fingerprint}'"
    unless Core.commentKinds.contains c.kind do
      throw s!"malformed worker output for {file}: invalid comment kind '{c.kind}'"
    if c.startLine == 0 || c.endLine < c.startLine then
      throw s!"malformed worker output for {file}: invalid line range {c.startLine}..{c.endLine}"
    comments := comments.push {
      kind := c.kind
      startLine := c.startLine
      endLine := c.endLine
      fingerprint := c.fingerprint
    }
  return comments

private def prependSearchPath (front rest : String) : String :=
  if rest == "" then front
  else front ++ String.singleton System.SearchPath.separator ++ rest

private structure WorkerEnvKey where
  useSharedLean : Bool
  wsDir : String
  leanPath : String
  leanSrcPath : String
  leanSysroot : String
  sharedLibPath : String
  dynlibs : Array String
  plugins : Array (String × Option String)
  deriving BEq, Hashable, Inhabited

private def targetEnvKey (target : LakeEnv.WorkerTargetSetup) : WorkerEnvKey :=
  let useShared := needsSharedLeanWorker target
  let stripLake := !useShared
  let filteredPlugins :=
    if stripLake then target.setup.plugins.filter (!Runner.isLakeSharedPlugin ·)
    else target.setup.plugins
  {
    useSharedLean := useShared
    wsDir := target.wsDir
    leanPath := target.leanPath
    leanSrcPath := target.leanSrcPath
    leanSysroot := target.leanSysroot
    sharedLibPath := target.sharedLibPath
    dynlibs := target.setup.dynlibs.map (·.toString)
    plugins := filteredPlugins.map fun p => (p.path.toString, p.initFn?)
  }

private structure TargetGroup where
  envKey : WorkerEnvKey
  batchKey : String
  importOrderKey : String
  prefix3Key : String
  items : Array (Nat × LakeEnv.WorkerTargetSetup)
  hNonEmpty : 0 < items.size

private structure TargetBatch where
  envKey : WorkerEnvKey
  batchKey : String
  importOrderKey : String
  prefix3Key : String
  cachePrefixLens : Array Nat
  items : Array (Nat × LakeEnv.WorkerTargetSetup)
  hNonEmpty : 0 < items.size
  weight : Nat
  sortRelPath : String

private def targetEffectiveImports (target : LakeEnv.WorkerTargetSetup) : Array Lean.Import :=
  (target.setup.imports? <|> target.header?.map (·.imports)).getD #[]

private def importSig (imp : Lean.Import) : String :=
  let flags :=
    (if imp.isExported then "p" else "-") ++
    (if imp.isMeta then "m" else "-") ++
    (if imp.importAll then "a" else "-")
  s!"{flags}:{imp.module}"

private def targetLevelTag (target : LakeEnv.WorkerTargetSetup) : String :=
  let isMod := target.setup.isModule || (target.header?.map (·.isModule) |>.getD false)
  let inSrv := Lean.Elab.inServer.get target.setup.options.toOptions
  if isMod then (if inSrv then "srv" else "exp") else "prv"

private def targetImportOrderKey (target : LakeEnv.WorkerTargetSetup) : String :=
  let imps := targetEffectiveImports target
  if imps.isEmpty then
    ""
  else
    targetLevelTag target ++ "\n" ++ String.intercalate "\n" (imps.map importSig).toList

private def targetPrefixKey (target : LakeEnv.WorkerTargetSetup) (len : Nat) : Option String :=
  let imps := targetEffectiveImports target
  if imps.size >= len && len > 0 then
    let slice := imps.extract 0 len
    some (targetLevelTag target ++ "\n" ++ String.intercalate "\n" (slice.map importSig).toList)
  else
    none

private def targetBatchKey (envKey : WorkerEnvKey) (target : LakeEnv.WorkerTargetSetup) : String :=
  let effectiveImports? := target.setup.imports? <|> target.header?.map (·.imports)
  let effectiveIsModule? :=
    if target.setup.isModule then some true
    else target.header?.map (·.isModule)
  let keyJson := match effectiveImports?, effectiveIsModule? with
    | some imps, some isMod =>
      Lean.toJson #[
        Lean.toJson "batch",
        Lean.toJson envKey.useSharedLean,
        Lean.toJson envKey.wsDir,
        Lean.toJson envKey.leanPath,
        Lean.toJson envKey.leanSrcPath,
        Lean.toJson envKey.leanSysroot,
        Lean.toJson envKey.sharedLibPath,
        Lean.toJson envKey.dynlibs,
        Lean.toJson envKey.plugins,
        Lean.toJson isMod,
        Runner.leanOptionsToJson target.setup.options,
        Runner.nameMapToJson target.setup.importArts,
        Lean.Json.arr (imps.map Runner.importToJson)
      ]
    | _, _ =>
      Lean.toJson #[
        Lean.toJson "solo",
        Lean.toJson target.relPath
      ]
  keyJson.compress

private def targetWeight (target : LakeEnv.WorkerTargetSetup) : Nat :=
  let artWeight := target.setup.importArts.size
  let impWeight := match target.setup.imports? <|> target.header?.map (·.imports) with
    | some imps => imps.size
    | none => 0
  artWeight * 10 + impWeight

private def weightTier (weight : Nat) : Nat :=
  if weight >= 5000 then 2
  else if weight >= 1000 then 1
  else 0

private def buildBatches (targets : Array LakeEnv.WorkerTargetSetup) (jobs : Nat) :
    Array TargetBatch := Id.run do
  let mut keyToGroup : Std.HashMap String Nat := {}
  let mut groups : Array TargetGroup := #[]
  for h : idx in [:targets.size] do
    let target := targets[idx]
    let envKey := targetEnvKey target
    let k := targetBatchKey envKey target
    if let some gIdx := keyToGroup[k]? then
      groups := groups.modify gIdx fun g => {
        g with
        items := g.items.push (idx, target)
        hNonEmpty := by
          rw [Array.size_push]
          exact Nat.succ_pos _
      }
    else
      keyToGroup := keyToGroup.insert k groups.size
      groups := groups.push {
        envKey
        batchKey := k
        importOrderKey := targetImportOrderKey target
        prefix3Key := (targetPrefixKey target 3).getD ""
        items := #[(idx, target)]
        hNonEmpty := by simp
      }
  let mut prefixCounts : Std.HashMap (WorkerEnvKey × String) Nat := {}
  let candidateLens : Array Nat := #[2, 3, 4, 5]
  for grp in groups do
    let rep := (grp.items[0]'grp.hNonEmpty).2
    for len in candidateLens do
      if let some pKey := targetPrefixKey rep len then
        let mapKey := (grp.envKey, pKey)
        prefixCounts := prefixCounts.insert mapKey ((prefixCounts[mapKey]?.getD 0) + 1)
  let workerCount := max 1 (min jobs targets.size)
  let maxBatchSize := max 4 ((targets.size + workerCount - 1) / workerCount)
  have hMaxPos : 0 < maxBatchSize := by
    change 0 < max 4 _
    omega
  let mut batches : Array TargetBatch := #[]
  for grp in groups do
    let rep := (grp.items[0]'grp.hNonEmpty).2
    let baseWeight := targetWeight rep
    let mut cacheLens : Array Nat := #[]
    for len in candidateLens do
      if let some pKey := targetPrefixKey rep len then
        if (prefixCounts[(grp.envKey, pKey)]?.getD 0) >= 2 then
          cacheLens := cacheLens.push len
    let mut start := 0
    while hStart : start < grp.items.size do
      let stop := min (start + maxBatchSize) grp.items.size
      let slice := grp.items.extract start stop
      have hSlice : 0 < slice.size := by
        simp only [slice, Array.size_extract, stop]
        omega
      batches := batches.push {
        envKey := grp.envKey
        batchKey := grp.batchKey
        importOrderKey := grp.importOrderKey
        prefix3Key := grp.prefix3Key
        cachePrefixLens := cacheLens
        items := slice
        hNonEmpty := hSlice
        weight := baseWeight + slice.size
        sortRelPath := (slice[0]'hSlice).2.relPath
      }
      start := stop
  return batches.qsort fun a b =>
    let tierA := weightTier a.weight
    let tierB := weightTier b.weight
    if tierA != tierB then
      tierA > tierB
    else if a.importOrderKey != b.importOrderKey then
      a.importOrderKey < b.importOrderKey
    else if a.batchKey != b.batchKey then
      a.batchKey < b.batchKey
    else if a.weight != b.weight then
      a.weight > b.weight
    else
      a.sortRelPath < b.sortRelPath

private structure PersistentWorker where
  child : IO.Process.Child { stdin := .piped, stdout := .piped, stderr := .piped }
  stderrTask : Task (Except IO.Error String)
  nextReqId : Nat := 1

private def spawnPersistentWorker (selfExe stageDir : System.FilePath)
    (entryLean? : Option System.FilePath) (envKey : WorkerEnvKey) : IO PersistentWorker := do
  let (cmd, args, leanPath) :=
    match entryLean?, envKey.useSharedLean with
    | some entryLean, true =>
      ( leanExeForSysroot envKey.leanSysroot
      , #["--run", entryLean.toString]
      , prependSearchPath stageDir.toString envKey.leanPath )
    | _, _ =>
      ( selfExe.toString
      , #["--worker-loop"]
      , envKey.leanPath )
  let child ← IO.Process.spawn {
    cmd
    args
    cwd := some (System.FilePath.mk envKey.wsDir)
    env := #[
      ("LEAN_PATH", some leanPath),
      ("LEAN_SRC_PATH", some envKey.leanSrcPath),
      ("LEAN_SYSROOT", some envKey.leanSysroot),
      (LakeEnv.sharedLibEnvVar, some envKey.sharedLibPath)
    ]
    stdin := .piped
    stdout := .piped
    stderr := .piped
  }
  let stderrTask ← IO.asTask child.stderr.readToEnd Task.Priority.dedicated
  return { child, stderrTask }

private def shutdownPersistentWorker (w : PersistentWorker) : IO (UInt32 × String) := do
  let waitRes ← (do
    let (_, child) ← w.child.takeStdin
    child.wait).toBaseIO
  let stderrRes ← IO.wait w.stderrTask
  match waitRes, stderrRes with
  | .ok exitCode, .ok stderr => return (exitCode, stderr)
  | .error err, _ => throw err
  | .ok _, .error err => throw err

private def killAndShutdownPersistentWorker (w : PersistentWorker) : IO (UInt32 × String) := do
  let _ ← w.child.kill.toBaseIO
  let waitRes ← (do
    let (_, child) ← w.child.takeStdin
    child.wait).toBaseIO
  let stderrRes ← IO.wait w.stderrTask
  match waitRes with
  | .ok exitCode =>
    let stderr := match stderrRes with
      | .ok s => s
      | .error _ => ""
    return (exitCode, stderr)
  | .error err => throw err

private def formatStderrSuffix (stderr : String) : String :=
  let trimmed := stderr.trimAscii.toString
  if trimmed.isEmpty then "" else s!" (stderr: {trimmed})"

private inductive StepResult where
  | ok (analysis : RatchetCore.FileAnalysis) (worker : PersistentWorker)
      (envPrivateBytes envDeltaTotalBytes : Nat) (reusedEnv : Bool)
  | retryFresh (worker : PersistentWorker)
  | failed (err : String)

private def runTargetOnWorker (w : PersistentWorker) (target : LakeEnv.WorkerTargetSetup)
    (stripLakePlugin : Bool) (cachePrefixLens : Array Nat) : BaseIO StepResult := do
  let reqId := w.nextReqId
  let lreq : Runner.LoopRequest := {
    reqId
    request := toRunnerRequest target stripLakePlugin
    cachePrefixLens
  }
  let rawLineRes ← (do
    w.child.stdin.putStr ((Lean.toJson lreq).compress ++ "\n")
    w.child.stdin.flush
    w.child.stdout.getLine).toBaseIO
  let rawLine ← match rawLineRes with
    | .ok line => pure line
    | .error e =>
      match ← (killAndShutdownPersistentWorker w).toBaseIO with
      | .ok (exitCode, stderr) =>
        return .failed s!"worker IPC failed on {target.relPath} (exit {exitCode}): {e}{formatStderrSuffix stderr}"
      | .error waitErr =>
        return .failed s!"worker IPC failed on {target.relPath}: {e} (wait failed: {waitErr})"
  if rawLine.isEmpty then
    match ← (shutdownPersistentWorker w).toBaseIO with
    | .ok (exitCode, stderr) =>
      return .failed s!"worker failed on {target.relPath} (exit {exitCode}): {stderr.trimAscii.toString}"
    | .error waitErr =>
      return .failed s!"worker failed on {target.relPath} (closed stdout; wait failed: {waitErr})"
  let line := rawLine.trimAscii.toString
  let resp : Runner.LoopResponse ← match Lean.Json.parse line >>= Lean.fromJson? with
    | .ok r => pure r
    | .error e =>
      match ← (killAndShutdownPersistentWorker w).toBaseIO with
      | .ok (exitCode, stderr) =>
        return .failed s!"malformed worker response for {target.relPath} (exit {exitCode}): {e}{formatStderrSuffix stderr}"
      | .error waitErr =>
        return .failed s!"malformed worker response for {target.relPath}: {e} (wait failed: {waitErr})"
  if resp.reqId != reqId || resp.relPath != target.relPath then
    let _ ← (killAndShutdownPersistentWorker w).toBaseIO
    return .failed s!"mismatched worker response for {target.relPath}: got reqId={resp.reqId} relPath='{resp.relPath}'"
  unless resp.ok do
    let _ ← (shutdownPersistentWorker w).toBaseIO
    return .failed s!"worker failed on {target.relPath}: {resp.error?.getD "unknown worker error"}"
  if resp.retryFresh then
    return .retryFresh w
  match validateWireComments target.relPath resp.comments with
  | .ok comments =>
    return .ok (RatchetCore.analyzeComments target.relPath comments) { w with nextReqId := reqId + 1 }
      resp.envPrivateBytes resp.envDeltaTotalBytes resp.reusedEnv
  | .error e =>
    let _ ← (killAndShutdownPersistentWorker w).toBaseIO
    return .failed e

private def maxWorkerPrivateBytes : Nat := 128 * 1024 * 1024

private def heavyEnvDeltaBytes : Nat := 512 * 1024 * 1024

private def maxWorkerDistinctEnvs : Nat := 128

private structure ActiveWorker where
  envKey : WorkerEnvKey
  lastBatchKey : String
  lastPrefix3Key : String
  worker : PersistentWorker
  cumulativePrivateBytes : Nat
  distinctEnvs : Nat
  hasHeavyUncached : Bool

private structure PoolState where
  taken : Array Bool
  firstUntaken : Nat
  results : Array (Option RatchetCore.FileAnalysis)
  firstError? : Option String

private def recordFirstError (poolMutex : Std.Mutex PoolState) (errMsg : String) : BaseIO Unit :=
  poolMutex.atomically do
    modify fun (st : PoolState) =>
      if st.firstError?.isNone then { st with firstError? := some errMsg }
      else st

private def resolveEntryLean? (entryLeanTask? : Option (Task (Except IO.Error System.FilePath)))
    (useSharedLean : Bool) : IO (Option System.FilePath) := do
  if !useSharedLean then
    return none
  match entryLeanTask? with
  | some t => some <$> IO.ofExcept (← IO.wait t)
  | none => throw <| IO.userError "internal error: missing staged shared Lean runner"

private def retireActiveWorker (poolMutex : Std.Mutex PoolState)
    (active? : Option ActiveWorker) (aborting : Bool) : BaseIO Unit := do
  match active? with
  | none => pure ()
  | some active =>
    match ← (shutdownPersistentWorker active.worker).toBaseIO with
    | .ok (exitCode, stderr) =>
      if !aborting && exitCode != 0 then
        recordFirstError poolMutex
          s!"worker exited with code {exitCode} after batch{formatStderrSuffix stderr}"
    | .error err =>
      if !aborting then
        recordFirstError poolMutex s!"failed to shut down worker cleanly: {err}"

private def pickNextBatch (batches : Array TargetBatch)
    (preferred? : Option (WorkerEnvKey × String × String)) (st : PoolState) :
    Option (Fin batches.size) × PoolState := Id.run do
  if st.firstError?.isSome then
    return (none, st)
  let mut start := st.firstUntaken
  while start < batches.size && st.taken.getD start false do
    start := start + 1
  let st := { st with firstUntaken := start }
  if hStart : start < batches.size then
    let mut exactMatch? : Option (Fin batches.size) := none
    let mut pref3Match? : Option (Fin batches.size) := none
    let mut envMatch? : Option (Fin batches.size) := none
    if let some (prefEnv, prefBatch, pref3) := preferred? then
      for h : i in [start:batches.size] do
        if !(st.taken.getD i false) then
          let b := batches[i]
          if b.envKey == prefEnv then
            if b.batchKey == prefBatch then
              exactMatch? := some ⟨i, h.upper⟩
              break
            else if !pref3.isEmpty && b.prefix3Key == pref3 && pref3Match?.isNone then
              pref3Match? := some ⟨i, h.upper⟩
            else if envMatch?.isNone then
              envMatch? := some ⟨i, h.upper⟩
    let chosen : Fin batches.size :=
      match exactMatch? with
      | some idx => idx
      | none =>
        match pref3Match? with
        | some idx => idx
        | none =>
          match envMatch? with
          | some idx => idx
          | none => ⟨start, hStart⟩
    let taken := st.taken.setIfInBounds chosen.1 true
    let nextStart := if chosen.1 == start then start + 1 else start
    return (some chosen, { st with taken, firstUntaken := nextStart })
  else
    return (none, st)

private def shouldRecycleWorker (active : ActiveWorker) : Bool :=
  active.cumulativePrivateBytes >= maxWorkerPrivateBytes ||
    active.distinctEnvs >= maxWorkerDistinctEnvs

private def spawnFreshActive (selfExe stageDir : System.FilePath)
    (entryLeanTask? : Option (Task (Except IO.Error System.FilePath))) (envKey : WorkerEnvKey)
    (poolMutex : Std.Mutex PoolState) : BaseIO (Option ActiveWorker) := do
  let entryLean? ← match ← (resolveEntryLean? entryLeanTask? envKey.useSharedLean).toBaseIO with
    | .ok e? => pure e?
    | .error err =>
      recordFirstError poolMutex (toString err)
      return none
  let abortedBeforeSpawn ← poolMutex.atomically do
    return (← get).firstError?.isSome
  if abortedBeforeSpawn then
    return none
  let fresh ← match ← (spawnPersistentWorker selfExe stageDir entryLean? envKey).toBaseIO with
    | .ok w => pure w
    | .error err =>
      recordFirstError poolMutex (toString err)
      return none
  return some {
    envKey
    lastBatchKey := ""
    lastPrefix3Key := ""
    worker := fresh
    cumulativePrivateBytes := 0
    distinctEnvs := 0
    hasHeavyUncached := false
  }

private def shouldPreRetireForBatch (active : ActiveWorker) (batch : TargetBatch) : Bool :=
  if active.envKey != batch.envKey then
    true
  else if active.hasHeavyUncached && weightTier batch.weight >= 1 then
    batch.batchKey != active.lastBatchKey &&
      (active.lastPrefix3Key.isEmpty || batch.prefix3Key != active.lastPrefix3Key)
  else
    false

private def runBatchOnActive (selfExe stageDir : System.FilePath)
    (entryLeanTask? : Option (Task (Except IO.Error System.FilePath))) (batch : TargetBatch)
    (active? : Option ActiveWorker) (poolMutex : Std.Mutex PoolState) :
    BaseIO (Option ActiveWorker) := do
  let abortedBeforeStart ← poolMutex.atomically do
    return (← get).firstError?.isSome
  if abortedBeforeStart then
    retireActiveWorker poolMutex active? true
    return none
  let mut curActive? := active?
  if let some active := curActive? then
    if shouldPreRetireForBatch active batch then
      retireActiveWorker poolMutex (some active) false
      curActive? := none
      let failedOnRetire ← poolMutex.atomically do
        return (← get).firstError?.isSome
      if failedOnRetire then
        return none
  let initActive ← match curActive? with
    | some active => pure active
    | none =>
      match ← spawnFreshActive selfExe stageDir entryLeanTask? batch.envKey poolMutex with
      | some a => pure a
      | none => return none
  let stripLakePlugin := !batch.envKey.useSharedLean
  let rec loop (idx : Nat) (active : ActiveWorker)
      (acc : Array (Nat × RatchetCore.FileAnalysis)) : BaseIO (Option ActiveWorker) := do
    if h : idx < batch.items.size then
      let aborted ← poolMutex.atomically do
        return (← get).firstError?.isSome
      if aborted then
        retireActiveWorker poolMutex (some active) true
        return none
      let (origIdx, target) := batch.items[idx]
      let runStep (a : ActiveWorker) :
          BaseIO (Option (RatchetCore.FileAnalysis × ActiveWorker)) := do
        match ← runTargetOnWorker a.worker target stripLakePlugin batch.cachePrefixLens with
        | .ok analysis w' privBytes deltaTotalBytes reusedEnv =>
          let a' : ActiveWorker := {
            a with
            worker := w'
            cumulativePrivateBytes :=
              if reusedEnv then a.cumulativePrivateBytes
              else a.cumulativePrivateBytes + privBytes
            distinctEnvs :=
              if reusedEnv then a.distinctEnvs
              else a.distinctEnvs + 1
            hasHeavyUncached :=
              a.hasHeavyUncached || (!reusedEnv && deltaTotalBytes >= heavyEnvDeltaBytes)
          }
          return some (analysis, a')
        | .retryFresh w' =>
          retireActiveWorker poolMutex (some { a with worker := w' }) false
          let failedOnRetire ← poolMutex.atomically do
            return (← get).firstError?.isSome
          if failedOnRetire then
            return none
          if a.distinctEnvs == 0 then
            recordFirstError poolMutex s!"worker requested fresh retry on already-fresh process for {target.relPath}"
            return none
          let some freshActive ← spawnFreshActive selfExe stageDir entryLeanTask? batch.envKey poolMutex
            | return none
          match ← runTargetOnWorker freshActive.worker target stripLakePlugin batch.cachePrefixLens with
          | .ok analysis w2 privBytes deltaTotalBytes _ =>
            let a2 : ActiveWorker := {
              freshActive with
              worker := w2
              cumulativePrivateBytes := privBytes
              distinctEnvs := 1
              hasHeavyUncached := deltaTotalBytes >= heavyEnvDeltaBytes
            }
            return some (analysis, a2)
          | .retryFresh w2 =>
            retireActiveWorker poolMutex (some { freshActive with worker := w2 }) true
            recordFirstError poolMutex s!"worker requested repeated fresh retry for {target.relPath}"
            return none
          | .failed err =>
            recordFirstError poolMutex err
            return none
        | .failed err =>
          recordFirstError poolMutex err
          return none
      match ← runStep active with
      | some (analysis, active') =>
        loop (idx + 1) active' (acc.push (origIdx, analysis))
      | none =>
        return none
    else
      poolMutex.atomically do
        modify fun (st : PoolState) =>
          acc.foldl (init := st) fun s (origIdx, analysis) =>
            { s with results := s.results.set! origIdx (some analysis) }
      let finishedActive := {
        active with
        lastBatchKey := batch.batchKey
        lastPrefix3Key := batch.prefix3Key
      }
      if shouldRecycleWorker finishedActive then
        retireActiveWorker poolMutex (some finishedActive) false
        return none
      else
        return some finishedActive
  termination_by batch.items.size - idx
  loop 0 initActive (Array.emptyWithCapacity batch.items.size)

def runWorkerPool (selfExe stageDir : System.FilePath) (targets : Array LakeEnv.WorkerTargetSetup)
    (jobs : Nat) : IO (Array RatchetCore.FileAnalysis) := do
  if jobs == 0 then
    throw <| IO.userError "--jobs must be at least 1"
  if targets.isEmpty then
    return #[]
  let sharedTarget? := targets.find? needsSharedLeanWorker
  let entryLeanTask? ← match sharedTarget? with
    | some t => some <$> IO.asTask (prepareSharedLeanRunner stageDir t.leanSysroot) Task.Priority.dedicated
    | none => pure none
  let batches := buildBatches targets jobs
  let workerCount := min jobs batches.size
  let poolMutex ← Std.Mutex.new {
    taken := Array.replicate batches.size false
    firstUntaken := 0
    results := Array.replicate targets.size none
    firstError? := none
    : PoolState
  }
  let mut tasks := Array.emptyWithCapacity workerCount
  for _ in [:workerCount] do
    let t ← BaseIO.asTask (prio := .dedicated) (do
      let mut active? : Option ActiveWorker := none
      let mut keepGoing := true
      while keepGoing do
        let preferred? := active?.map fun a => (a.envKey, a.lastBatchKey, a.lastPrefix3Key)
        let picked? : Option (Fin batches.size) ← poolMutex.atomically do
          let (choice?, st') := pickNextBatch batches preferred? (← get)
          set st'
          return choice?
        match picked? with
        | none => keepGoing := false
        | some batchIdx =>
          active? ← runBatchOnActive selfExe stageDir entryLeanTask? batches[batchIdx] active? poolMutex
      let aborted ← poolMutex.atomically do
        return (← get).firstError?.isSome
      retireActiveWorker poolMutex active? aborted)
    tasks := tasks.push t
  for t in tasks do
    IO.wait t
  if let some stask := entryLeanTask? then
    discard <| IO.wait stask
  let finalSt ← poolMutex.atomically get
  if let some errMsg := finalSt.firstError? then
    throw <| IO.userError errMsg
  let mut out := Array.emptyWithCapacity targets.size
  for idx in [:targets.size] do
    match finalSt.results[idx]! with
    | some a => out := out.push a
    | none => throw <| IO.userError s!"missing worker result for {targets[idx]!.relPath}"
  return out

end NoComments.Worker
