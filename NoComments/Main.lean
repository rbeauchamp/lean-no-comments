import Std.Sync.Mutex
import NoComments.Core
import NoComments.Config
import NoComments.ConfigIO
import NoComments.Init
import NoComments.LakeEnv
import NoComments.RatchetCore
import NoComments.Ratchet
import NoComments.Worker

open NoComments

private def toolVersion : String := "0.5.0"

private inductive CheckTarget where
  | full (bootstrap : Bool)
  | singleFile (file : String) (bootstrap : Bool)
  | shard (spec : RatchetCore.ShardSpec)

private inductive CommandMode where
  | init (ratchet? : Option String) (force : Bool) (baseRef? : Option String)
  | inventory (file? : Option String) (asJson : Bool)
  | check (target : CheckTarget) (baseRef? : Option String)

private structure CliOptions where
  repo? : Option String := none
  config? : Option String := none
  jobs? : Option Nat := none
  mode? : Option CommandMode := none
  showHelp : Bool := false
  showVersion : Bool := false

private def usageText : String :=
  String.intercalate "\n" [
    "Usage:",
    "  no-comments init [--ratchet <path>] [--force] [--base-ref <ref>] [--repo <dir>] [--config <path>] [--jobs <n>]",
    "  no-comments inventory [<file>] [--file <file>] [--json] [--repo <dir>] [--config <path>] [--jobs <n>]",
    "  no-comments check [--file <file>] [--base-ref <ref>] [--bootstrap] [--repo <dir>] [--config <path>] [--jobs <n>]",
    "  no-comments check --shard <s/K> [--base-ref <ref>] [--repo <dir>] [--config <path>] [--jobs <n>]",
    "  no-comments [--version | --help]"
  ]

private def requireArgValue (flag val : String) : Except String String := do
  if val == "" || val.startsWith "-" then
    throw s!"invalid value '{val}' for {flag}"
  return val

private def applyFileFlag (st : CliOptions) (flag rawFile : String) : Except String CliOptions := do
  match st.mode? with
  | some (.inventory none asJson) =>
    return { st with mode? := some (.inventory (some (← requireArgValue flag rawFile)) asJson) }
  | some (.inventory (some _) _) =>
    throw s!"duplicate target file '{rawFile}'"
  | some (.check (.full bootstrap) baseRef?) =>
    return { st with mode? := some (.check (.singleFile (← requireArgValue flag rawFile) bootstrap) baseRef?) }
  | some (.check (.singleFile _ _) _) =>
    throw s!"duplicate target file '{rawFile}'"
  | some (.check (.shard _) _) =>
    throw "--file cannot be combined with --shard"
  | some (.init ..) =>
    throw "--file is supported only with `inventory` or `check`"
  | none =>
    throw "--file must follow subcommand (`inventory` or `check`)"

private def applyShardFlag (st : CliOptions) (raw : String) : Except String CliOptions := do
  match st.mode? with
  | some (.check (.full false) baseRef?) =>
    let spec ← RatchetCore.parseShardSpec raw
    return { st with mode? := some (.check (.shard spec) baseRef?) }
  | some (.check (.full true) _) =>
    throw "--shard cannot be combined with --bootstrap"
  | some (.check (.singleFile _ _) _) =>
    throw "--shard cannot be combined with --file"
  | some (.check (.shard _) _) =>
    throw "duplicate --shard"
  | _ =>
    throw "--shard is supported only with `check`"

private def parseArgs (args : List String) (st : CliOptions := {}) :
    Except String CliOptions := do
  match args with
  | [] =>
    if st.showHelp || st.showVersion then
      return st
    else if st.mode?.isNone then
      throw "missing subcommand (`init`, `inventory`, or `check`); run with --help"
    else
      return st
  | "--help" :: rest | "-h" :: rest =>
    parseArgs rest { st with showHelp := true }
  | "--version" :: rest | "-V" :: rest =>
    parseArgs rest { st with showVersion := true }
  | "--repo" :: dir :: rest =>
    parseArgs rest { st with repo? := some (← requireArgValue "--repo" dir) }
  | ["--repo"] =>
    throw "missing directory after --repo"
  | "--config" :: path :: rest =>
    parseArgs rest { st with config? := some (← requireArgValue "--config" path) }
  | ["--config"] =>
    throw "missing path after --config"
  | "--jobs" :: nStr :: rest | "-j" :: nStr :: rest =>
    let some n := nStr.toNat?
      | throw s!"invalid integer '{nStr}' for --jobs"
    if n == 0 then throw "--jobs must be at least 1"
    parseArgs rest { st with jobs? := some n }
  | ["--jobs"] =>
    throw "missing integer after --jobs"
  | ["-j"] =>
    throw "missing integer after -j"
  | "--file" :: f :: rest =>
    parseArgs rest (← applyFileFlag st "--file" f)
  | ["--file"] =>
    match st.mode? with
    | none => throw "--file must follow subcommand (`inventory` or `check`)"
    | some (.init ..) => throw "--file is supported only with `inventory` or `check`"
    | some (.check (.shard _) _) => throw "--file cannot be combined with --shard"
    | some _ => throw "missing path after --file"
  | "--ratchet" :: path :: rest =>
    match st.mode? with
    | some (.init none force baseRef?) =>
      parseArgs rest { st with mode? := some (.init (some (← requireArgValue "--ratchet" path)) force baseRef?) }
    | some (.init (some _) _ _) =>
      throw "duplicate --ratchet"
    | _ =>
      throw "--ratchet is supported only with `init`"
  | ["--ratchet"] =>
    match st.mode? with
    | some (.init (some _) _ _) => throw "duplicate --ratchet"
    | some (.init none _ _) => throw "missing path after --ratchet"
    | _ => throw "--ratchet is supported only with `init`"
  | "--force" :: rest =>
    match st.mode? with
    | some (.init ratchet? _ baseRef?) =>
      parseArgs rest { st with mode? := some (.init ratchet? true baseRef?) }
    | _ =>
      throw "--force is supported only with `init`"
  | "--shard" :: raw :: rest =>
    parseArgs rest (← applyShardFlag st raw)
  | ["--shard"] =>
    match st.mode? with
    | some (.check (.full true) _) => throw "--shard cannot be combined with --bootstrap"
    | some (.check (.singleFile _ _) _) => throw "--shard cannot be combined with --file"
    | some (.check (.shard _) _) => throw "duplicate --shard"
    | some (.check (.full false) _) => throw "missing shard specification '<s/K>' after --shard"
    | _ => throw "--shard is supported only with `check`"
  | "--json" :: rest =>
    match st.mode? with
    | some (.inventory file? _) =>
      parseArgs rest { st with mode? := some (.inventory file? true) }
    | some (.check ..) | some (.init ..) =>
      throw "--json is supported only with `inventory`"
    | none =>
      throw "--json must follow `inventory`"
  | "--base-ref" :: ref :: rest =>
    match st.mode? with
    | some (.check target none) =>
      parseArgs rest { st with mode? := some (.check target (some (← requireArgValue "--base-ref" ref))) }
    | some (.check _ (some _)) =>
      throw "duplicate --base-ref"
    | some (.init ratchet? force none) =>
      parseArgs rest { st with mode? := some (.init ratchet? force (some (← requireArgValue "--base-ref" ref))) }
    | some (.init _ _ (some _)) =>
      throw "duplicate --base-ref"
    | _ =>
      throw "--base-ref is supported only with `check` or `init` and requires a ref"
  | ["--base-ref"] =>
    throw "--base-ref is supported only with `check` or `init` and requires a ref"
  | "--bootstrap" :: rest =>
    match st.mode? with
    | some (.check (.full _) baseRef?) =>
      parseArgs rest { st with mode? := some (.check (.full true) baseRef?) }
    | some (.check (.singleFile f _) baseRef?) =>
      parseArgs rest { st with mode? := some (.check (.singleFile f true) baseRef?) }
    | some (.check (.shard _) _) =>
      throw "--bootstrap cannot be combined with --shard"
    | _ =>
      throw "--bootstrap is supported only with `check`"
  | arg :: rest =>
    if arg.startsWith "--repo=" then
      parseArgs rest { st with repo? := some (← requireArgValue "--repo=" (arg.drop 7).toString) }
    else if arg.startsWith "--config=" then
      parseArgs rest { st with config? := some (← requireArgValue "--config=" (arg.drop 9).toString) }
    else if arg.startsWith "--jobs=" then
      let nStr := (arg.drop 7).toString
      let some n := nStr.toNat?
        | throw s!"invalid integer '{nStr}' for --jobs"
      if n == 0 then throw "--jobs must be at least 1"
      parseArgs rest { st with jobs? := some n }
    else if arg.startsWith "--file=" then
      parseArgs rest (← applyFileFlag st "--file=" (arg.drop 7).toString)
    else if arg.startsWith "--shard=" then
      parseArgs rest (← applyShardFlag st (arg.drop 8).toString)
    else if arg.startsWith "--ratchet=" then
      let path ← requireArgValue "--ratchet=" (arg.drop 10).toString
      match st.mode? with
      | some (.init none force baseRef?) =>
        parseArgs rest { st with mode? := some (.init (some path) force baseRef?) }
      | some (.init (some _) _ _) =>
        throw "duplicate --ratchet"
      | _ =>
        throw "--ratchet is supported only with `init`"
    else if arg.startsWith "--base-ref=" then
      let ref ← requireArgValue "--base-ref=" (arg.drop 11).toString
      match st.mode? with
      | some (.check target none) =>
        parseArgs rest { st with mode? := some (.check target (some ref)) }
      | some (.check _ (some _)) =>
        throw "duplicate --base-ref"
      | some (.init ratchet? force none) =>
        parseArgs rest { st with mode? := some (.init ratchet? force (some ref)) }
      | some (.init _ _ (some _)) =>
        throw "duplicate --base-ref"
      | _ =>
        throw "--base-ref is supported only with `check` or `init`"
    else if arg == "init" && st.mode?.isNone then
      parseArgs rest { st with mode? := some (.init none false none) }
    else if arg == "inventory" && st.mode?.isNone then
      parseArgs rest { st with mode? := some (.inventory none false) }
    else if arg == "check" && st.mode?.isNone then
      parseArgs rest { st with mode? := some (.check (.full false) none) }
    else if !arg.startsWith "-" then
      match st.mode? with
      | some (.inventory none asJson) =>
        parseArgs rest { st with mode? := some (.inventory (some arg) asJson) }
      | some (.inventory (some _) _) =>
        throw s!"unexpected extra positional argument '{arg}'"
      | _ =>
        throw s!"unexpected argument '{arg}'"
    else
      throw s!"unknown flag '{arg}'"

private def defaultJobs : Nat :=
  let hw := (System.Platform.Internal.getHardwareConcurrency ()).toNat
  min (max 1 hw) 8

private structure StagedWorkspace where
  wsCfg : Config.WorkspaceConfig
  reqs : Array LakeEnv.SetupFileRequest
  stageDir : System.FilePath

private structure PrepPoolState where
  nextGroupIdx : Nat
  results : Array (Option (Array LakeEnv.WorkerTargetSetup))
  firstError? : Option IO.Error

private def prepareStagedSequential (selfExe repoRoot : System.FilePath)
    (staged : Array StagedWorkspace) : IO (Array LakeEnv.WorkerTargetSetup) := do
  let mut allTargets : Array LakeEnv.WorkerTargetSetup := #[]
  for item in staged do
    let prepared ←
      LakeEnv.prepareWorkspaceTargets selfExe repoRoot item.wsCfg item.reqs item.stageDir
    allTargets := allTargets ++ prepared
  return allTargets

private def prepareStagedWorkspaces (selfExe repoRoot : System.FilePath)
    (staged : Array StagedWorkspace) (jobs : Nat) : IO (Array LakeEnv.WorkerTargetSetup) := do
  if staged.isEmpty then
    return #[]
  if staged.size == 1 || jobs <= 1 then
    return ← prepareStagedSequential selfExe repoRoot staged
  let mut keyToGroup : Std.HashMap String Nat := {}
  let mut groupWsDirs : Array System.FilePath := #[]
  let mut groups : Array (Array (Nat × StagedWorkspace)) := #[]
  let mut allResolved := true
  for h : idx in [:staged.size] do
    let item := staged[idx]
    match ← LakeEnv.resolveLakeLockKey? repoRoot item.wsCfg with
    | none =>
      allResolved := false
      break
    | some realWsDir =>
      let k := realWsDir.toString
      if let some gIdx := keyToGroup[k]? then
        groups := groups.modify gIdx (·.push (idx, item))
      else
        keyToGroup := keyToGroup.insert k groups.size
        groupWsDirs := groupWsDirs.push realWsDir
        groups := groups.push #[(idx, item)]
  let mut allDisjoint := true
  if allResolved then
    for h1 : i in [:groupWsDirs.size] do
      for h2 : j in [:groupWsDirs.size] do
        if i < j && !LakeEnv.lakeStorageDisjoint groupWsDirs[i] groupWsDirs[j] then
          allDisjoint := false
  if !allResolved || !allDisjoint || groups.size <= 1 then
    return ← prepareStagedSequential selfExe repoRoot staged
  let workerCount := min jobs groups.size
  let poolMutex ← Std.Mutex.new {
    nextGroupIdx := 0
    results := Array.replicate staged.size none
    firstError? := none
    : PrepPoolState
  }
  let mut tasks := Array.emptyWithCapacity workerCount
  for _ in [:workerCount] do
    let t ← BaseIO.asTask (prio := .dedicated) (do
      let mut keepGoing := true
      while keepGoing do
        let picked? : Option (Fin groups.size) ← poolMutex.atomically do
          let st ← get
          if st.firstError?.isSome then
            return none
          else if h : st.nextGroupIdx < groups.size then
            let idx : Fin groups.size := ⟨st.nextGroupIdx, h⟩
            set { st with nextGroupIdx := st.nextGroupIdx + 1 }
            return some idx
          else
            return none
        match picked? with
        | none => keepGoing := false
        | some gIdx =>
          for (origIdx, item) in groups[gIdx] do
            let aborted ← poolMutex.atomically do
              return (← get).firstError?.isSome
            if aborted then
              break
            match ← (LakeEnv.prepareWorkspaceTargets selfExe repoRoot item.wsCfg item.reqs item.stageDir).toBaseIO with
            | .ok prepared =>
              poolMutex.atomically do
                modify fun (st : PrepPoolState) =>
                  { st with results := st.results.set! origIdx (some prepared) }
            | .error err =>
              poolMutex.atomically do
                modify fun (st : PrepPoolState) =>
                  if st.firstError?.isNone then { st with firstError? := some err }
                  else st
              break)
    tasks := tasks.push t
  for t in tasks do
    IO.wait t
  let finalSt ← poolMutex.atomically get
  if let some err := finalSt.firstError? then
    throw err
  let mut allTargets : Array LakeEnv.WorkerTargetSetup := #[]
  for h : idx in [:staged.size] do
    match finalSt.results[idx]? with
    | some (some prepared) => allTargets := allTargets ++ prepared
    | _ =>
      throw <| IO.userError s!"missing workspace setup result for {staged[idx].wsCfg.dir}"
  return allTargets

private inductive TargetSelection where
  | all
  | singleFile (file : String)
  | shard (spec : RatchetCore.ShardSpec)

private def groupAndPrepareTargets (selfExe repoRoot : System.FilePath)
    (cfg : Config.RepoConfig) (classified : Array Config.ClassifiedFile)
    (selection : TargetSelection) (stageDir : System.FilePath) (jobs : Nat) :
    IO (Array LakeEnv.WorkerTargetSetup × Array String × Array String) := do
  let mut checkedFiles : Array String := #[]
  let mut excludedFiles : Array String := #[]
  let mut checkedItems : Array (String × Nat × String × Bool) := #[]
  for item in classified do
    match item with
    | .excluded rel rule =>
      excludedFiles := excludedFiles.push rel
      if let .singleFile t := selection then
        if t == rel then
          throw <| IO.userError s!"file '{rel}' is excluded by config ({rule.reason})"
    | .checked rel wsIdx wsRel isTool =>
      checkedFiles := checkedFiles.push rel
      checkedItems := checkedItems.push (rel, wsIdx, wsRel, isTool)
  let mut perWs : Array (Array LakeEnv.SetupFileRequest) :=
    Array.replicate cfg.workspaces.size #[]
  match selection with
  | .all =>
    for (rel, wsIdx, wsRel, isTool) in checkedItems do
      perWs := perWs.modify wsIdx (·.push { relPath := rel, wsRelPath := wsRel, isTool })
  | .singleFile t =>
    let mut foundTarget := false
    for (rel, wsIdx, wsRel, isTool) in checkedItems do
      if t == rel then
        foundTarget := true
        perWs := perWs.modify wsIdx (·.push { relPath := rel, wsRelPath := wsRel, isTool })
    unless foundTarget do
      throw <| IO.userError s!"target file '{t}' is not a tracked Lean file in {repoRoot}"
  | .shard spec =>
    let sortedChecked := RatchetCore.sortCheckedFiles checkedFiles
    if let some dup := RatchetCore.firstDuplicateSorted sortedChecked.toList then
      throw <| IO.userError s!"duplicate checked file '{dup}'"
    let shardFiles := RatchetCore.selectShardFiles spec checkedFiles
    let shardSet : Std.HashMap String Unit := shardFiles.foldl (fun m f => m.insert f ()) {}
    for (rel, wsIdx, wsRel, isTool) in checkedItems do
      if shardSet.contains rel then
        perWs := perWs.modify wsIdx (·.push { relPath := rel, wsRelPath := wsRel, isTool })
  let mut stagedWorkspaces : Array StagedWorkspace := #[]
  for h : wsIdx in [:cfg.workspaces.size] do
    let reqs := perWs[wsIdx]?.getD #[]
    unless reqs.isEmpty do
      let wsStageDir := stageDir / s!"ws-{wsIdx}"
      IO.FS.createDirAll wsStageDir
      stagedWorkspaces := stagedWorkspaces.push {
        wsCfg := cfg.workspaces[wsIdx]
        reqs
        stageDir := wsStageDir
      }
  let allTargets ← prepareStagedWorkspaces selfExe repoRoot stagedWorkspaces jobs
  return (allTargets, checkedFiles, excludedFiles)

private def formatRatchetJson (analyses : Array RatchetCore.FileAnalysis) : String :=
  let nonEmpty := (analyses.filter (!·.comments.isEmpty)).qsort (fun a b => a.file < b.file)
  if nonEmpty.isEmpty then
    "[]"
  else
    let entries := nonEmpty.map fun a =>
      let fps := a.fingerprints.values.map fun fp => s!"    {Lean.Json.compress (Lean.Json.str fp)}"
      let fpBlock := String.intercalate ",\n" fps.toList
      s!"  \{\"file\": {Lean.Json.compress (Lean.Json.str a.file)}, \"comments\": {a.comments.size}, \"lines\": {a.lines}, \"fingerprints\": [\n{fpBlock}\n  ]}"
    "[\n" ++ String.intercalate ",\n" entries.toList ++ "\n]"

private def printHumanInventory (analyses : Array RatchetCore.FileAnalysis)
    (checkedCount excludedCount : Nat) (singleFile? : Option String) : IO Unit := do
  let sorted := analyses.qsort (fun a b => a.file < b.file)
  let mut filesWithComments : Nat := 0
  let mut totalComments : Nat := 0
  let mut totalLines : Nat := 0
  for a in sorted do
    if !a.comments.isEmpty then
      filesWithComments := filesWithComments + 1
      totalComments := totalComments + a.comments.size
      totalLines := totalLines + a.lines
      IO.println s!"{a.file}: {a.comments.size} comment(s), {a.lines} line(s)"
      if singleFile?.isSome then
        for c in a.comments do
          IO.println s!"  {c.fingerprint} {c.kind} L{c.startLine}-L{c.endLine}"
    else if singleFile?.isSome then
      IO.println s!"{a.file}: 0 comment(s), 0 line(s)"
  if singleFile?.isNone then
    let exclNote := if excludedCount > 0 then s!" ({excludedCount} excluded)" else ""
    IO.println s!"{filesWithComments}/{checkedCount} files with comments, {totalComments} comment(s), {totalLines} line(s){exclNote}"

private def runUserCli (rawArgs : List String) : IO Unit := do
  let opts ← match parseArgs rawArgs with
    | .ok o => pure o
    | .error e => throw <| IO.userError s!"{e}\n\n{usageText}"
  if opts.showHelp then
    IO.println usageText
    return
  if opts.showVersion then
    IO.println s!"no-comments {toolVersion} (Lean {LakeEnv.compiledLeanVersion} {Lean.githash})"
    return
  let some mode := opts.mode?
    | throw <| IO.userError usageText
  let selfExe ← IO.appPath
  let repoArg := System.FilePath.mk (opts.repo?.getD ".")
  let repoRoot ← ConfigIO.verifyGitRoot repoArg
  let configPath := match opts.config? with
    | some p =>
      let fp := System.FilePath.mk p
      if fp.isAbsolute then fp else repoRoot / fp
    | none => repoRoot / ".no-comments.json"
  let jobs := opts.jobs?.getD defaultJobs
  match mode with
  | .init ratchetOpt force baseRef? =>
    let initConfigPath ← Init.resolveInitConfigPath repoRoot opts.config?
    let rawRatchet := ratchetOpt.getD "comment-ratchet.json"
    let ratchetRel ← match Config.normalizeRelFile "config.ratchet" rawRatchet with
      | .ok r => pure r
      | .error e => throw <| IO.userError e
    let ratchetPath := repoRoot / ratchetRel
    Init.checkSafeRepoRelParents "ratchet file" repoRoot ratchetRel
    Init.checkWriteTarget "config file" initConfigPath force
    Init.checkWriteTarget "ratchet file" ratchetPath force
    let canonConfig ← Init.canonicalTargetPath initConfigPath
    let canonRatchet ← Init.canonicalTargetPath ratchetPath
    if canonConfig == canonRatchet then
      throw <| IO.userError s!"config path and ratchet path must differ: {initConfigPath}"
    let workspaceDirs ← Init.discoverWorkspaceDirs repoRoot
    let (cfg, cfgText) ← match Init.buildInitConfig workspaceDirs ratchetRel with
      | .ok res => pure res
      | .error e => throw <| IO.userError e
    let tracked ← ConfigIO.listTrackedLeanFiles repoRoot
    let classified ← match Config.classifyTrackedFiles cfg tracked with
      | .ok c => pure c
      | .error e => throw <| IO.userError s!"repository coverage check failed: {e}"
    let (baseSha, baseRatchet?) ←
      Ratchet.resolveBaseRatchet repoRoot cfg.ratchet baseRef? true
    let usedBootstrap := baseRatchet?.isNone
    let stageDir ← IO.FS.createTempDir
    try
      let (targets, checkedFiles, excludedFiles) ←
        groupAndPrepareTargets selfExe repoRoot cfg classified .all stageDir jobs
      let analyses ← Worker.runWorkerPool selfExe stageDir targets jobs
      let ratchetJson := formatRatchetJson analyses
      let generatedRatchet ← match Lean.Json.parse ratchetJson >>= RatchetCore.parseRatchetJson with
        | .ok m => pure m
        | .error e => throw <| IO.userError s!"generated ratchet JSON failed validation: {e}"
      match RatchetCore.validateCheck analyses checkedFiles excludedFiles generatedRatchet baseRatchet? none with
      | .error e => throw <| IO.userError e
      | .ok () => pure ()
      Init.writeFileStrict initConfigPath cfgText
      Init.writeFileStrict ratchetPath (ratchetJson ++ "\n")
      let loadedCfg ← ConfigIO.loadConfig initConfigPath
      if loadedCfg != cfg then
        throw <| IO.userError s!"reloaded config {initConfigPath} did not match initialized config"
      let loadedRatchet ← Ratchet.loadCurrentRatchet repoRoot loadedCfg.ratchet
      match RatchetCore.validateCheck analyses checkedFiles excludedFiles loadedRatchet baseRatchet? none with
      | .error e => throw <| IO.userError e
      | .ok () =>
        let totalComments := analyses.foldl (fun acc a => acc + a.comments.size) 0
        let totalLines := analyses.foldl (fun acc a => acc + a.lines) 0
        let shortSha := if baseSha.length > 12 then (baseSha.take 12).toString else baseSha
        let bootstrapNote := if usedBootstrap then s!" [bootstrap: no base ratchet at {shortSha}]" else ""
        let exclNote := if !excludedFiles.isEmpty then s!" ({excludedFiles.size} excluded)" else ""
        IO.println s!"wrote {initConfigPath} ({cfg.workspaces.size} workspace(s))"
        IO.println s!"wrote {ratchetPath} ({totalComments} comment(s), {totalLines} line(s))"
        IO.println s!"ok: {analyses.size} file(s) checked{exclNote}, {totalComments} comment(s), {totalLines} line(s), merge-base {shortSha}{bootstrapNote}"
    finally
      if (← stageDir.pathExists) then
        IO.FS.removeDirAll stageDir
  | .inventory file? asJson =>
    let cfg ← ConfigIO.loadConfig configPath
    let tracked ← ConfigIO.listTrackedLeanFiles repoRoot
    let classified ← match Config.classifyTrackedFiles cfg tracked with
      | .ok c => pure c
      | .error e => throw <| IO.userError s!"repository coverage check failed: {e}"
    let stageDir ← IO.FS.createTempDir
    try
      let targetRel? ← file?.mapM (ConfigIO.resolveTargetFile repoRoot)
      let selection := match targetRel? with
        | some rel => TargetSelection.singleFile rel
        | none => TargetSelection.all
      let (targets, checkedFiles, excludedFiles) ←
        groupAndPrepareTargets selfExe repoRoot cfg classified selection stageDir jobs
      let analyses ← Worker.runWorkerPool selfExe stageDir targets jobs
      if asJson then
        IO.println (formatRatchetJson analyses)
      else
        printHumanInventory analyses checkedFiles.size excludedFiles.size targetRel?
    finally
      if (← stageDir.pathExists) then
        IO.FS.removeDirAll stageDir
  | .check target baseRef? =>
    let cfg ← ConfigIO.loadConfig configPath
    let tracked ← ConfigIO.listTrackedLeanFiles repoRoot
    let classified ← match Config.classifyTrackedFiles cfg tracked with
      | .ok c => pure c
      | .error e => throw <| IO.userError s!"repository coverage check failed: {e}"
    let stageDir ← IO.FS.createTempDir
    try
      match target with
      | .full bootstrap =>
        let currentRatchet ← Ratchet.loadCurrentRatchet repoRoot cfg.ratchet
        let (baseSha, baseRatchet?) ←
          Ratchet.resolveBaseRatchet repoRoot cfg.ratchet baseRef? bootstrap
        let usedBootstrap := baseRatchet?.isNone
        let (targets, checkedFiles, excludedFiles) ←
          groupAndPrepareTargets selfExe repoRoot cfg classified .all stageDir jobs
        let analyses ← Worker.runWorkerPool selfExe stageDir targets jobs
        match RatchetCore.validateCheck analyses checkedFiles excludedFiles currentRatchet baseRatchet? none with
        | .error e => throw <| IO.userError e
        | .ok () =>
          let totalComments := analyses.foldl (fun acc a => acc + a.comments.size) 0
          let totalLines := analyses.foldl (fun acc a => acc + a.lines) 0
          let shortSha := if baseSha.length > 12 then (baseSha.take 12).toString else baseSha
          let bootstrapNote := if usedBootstrap then s!" [bootstrap: no base ratchet at {shortSha}]" else ""
          let exclNote := if !excludedFiles.isEmpty then s!" ({excludedFiles.size} excluded)" else ""
          IO.println s!"ok: {analyses.size} file(s) checked{exclNote}, {totalComments} comment(s), {totalLines} line(s), merge-base {shortSha}{bootstrapNote}"
      | .singleFile file bootstrap =>
        let targetRel ← ConfigIO.resolveTargetFile repoRoot file
        let currentRatchet ← Ratchet.loadCurrentRatchet repoRoot cfg.ratchet
        let (baseSha, baseRatchet?) ←
          Ratchet.resolveBaseRatchet repoRoot cfg.ratchet baseRef? bootstrap
        let usedBootstrap := baseRatchet?.isNone
        let (targets, checkedFiles, excludedFiles) ←
          groupAndPrepareTargets selfExe repoRoot cfg classified (.singleFile targetRel) stageDir jobs
        let analyses ← Worker.runWorkerPool selfExe stageDir targets jobs
        match RatchetCore.validateCheck analyses checkedFiles excludedFiles currentRatchet baseRatchet? (some targetRel) with
        | .error e => throw <| IO.userError e
        | .ok () =>
          let totalComments := analyses.foldl (fun acc a => acc + a.comments.size) 0
          let totalLines := analyses.foldl (fun acc a => acc + a.lines) 0
          let shortSha := if baseSha.length > 12 then (baseSha.take 12).toString else baseSha
          let bootstrapNote := if usedBootstrap then s!" [bootstrap: no base ratchet at {shortSha}]" else ""
          IO.println s!"ok: {analyses.size} file(s) checked, {totalComments} comment(s), {totalLines} line(s), merge-base {shortSha}{bootstrapNote}"
      | .shard spec =>
        let currentRatchet ← Ratchet.loadCurrentRatchet repoRoot cfg.ratchet
        let (baseSha, baseRatchet?) ←
          Ratchet.resolveBaseRatchet repoRoot cfg.ratchet baseRef? false
        unless baseRatchet?.isSome do
          throw <| IO.userError "missing merge-base ratchet for sharded check"
        let (targets, checkedFiles, excludedFiles) ←
          groupAndPrepareTargets selfExe repoRoot cfg classified (.shard spec) stageDir jobs
        let analyses ← Worker.runWorkerPool selfExe stageDir targets jobs
        match RatchetCore.validateShardCheck analyses checkedFiles excludedFiles currentRatchet baseRatchet? spec with
        | .error e => throw <| IO.userError e
        | .ok () =>
          let totalComments := analyses.foldl (fun acc a => acc + a.comments.size) 0
          let totalLines := analyses.foldl (fun acc a => acc + a.lines) 0
          let shortSha := if baseSha.length > 12 then (baseSha.take 12).toString else baseSha
          IO.println s!"ok: shard {spec.index}/{spec.count}: {analyses.size}/{checkedFiles.size} file(s) checked ({excludedFiles.size} excluded), {totalComments} comment(s), {totalLines} line(s), merge-base {shortSha}"
    finally
      if (← stageDir.pathExists) then
        IO.FS.removeDirAll stageDir

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["--print-env"] =>
      LakeEnv.runPrintEnvMode
    | ["--workspace-setup"] =>
      LakeEnv.runWorkspaceSetupMode
    | ["--worker"] =>
      Worker.runWorkerMode
    | ["--worker-loop"] =>
      Worker.runWorkerLoopMode
    | ["--scan-oleans"] =>
      Runner.runScanOLeansMode
    | _ =>
      runUserCli args
    return 0
  catch err =>
    IO.eprintln s!"error: {err}"
    return 1
