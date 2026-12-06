module

import Lean.ExtraModUses
import Lean.Elab.Import
import Lake.Config.LeanExe
import Lake.Load.Package
import LeanIntent.Cone
import LeanIntent.CodeAudit
import LeanIntent.Confirmation.Read
import LeanIntent.Implementation.Read
import LeanIntent.Required.Read
import LeanIntent.Execution.Lake
import LeanIntent.Execution.Read
import NoCommentsSpecification

open Lean
open LeanIntent

def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

def recordNames : List Name :=
  [ `NoCommentsSpecification.CoreRecords.isFingerprintRecord
  , `NoCommentsSpecification.CoreRecords.fingerprintRecord
  , `NoCommentsSpecification.CoreRecords.checkTokenRecord
  , `NoCommentsSpecification.CoreRecords.collectRangesRecord
  , `NoCommentsSpecification.CoreRecords.sourceOrderRecord
  , `NoCommentsSpecification.CoreRecords.distinctCommentLinesRecord
  , `NoCommentsSpecification.CoreRecords.firstOutOfOrderRecord
  , `NoCommentsSpecification.CoreRecords.sortFingerprintsRecord
  , `NoCommentsSpecification.CoreRecords.missingFromRecord
  , `NoCommentsSpecification.ConfigRecords.parseConfigRecord
  , `NoCommentsSpecification.ConfigRecords.classifyFileRecord
  , `NoCommentsSpecification.ConfigRecords.classifyTrackedRecord
  , `NoCommentsSpecification.RatchetRecords.analyzeCommentsRecord
  , `NoCommentsSpecification.RatchetRecords.parseRatchetRecord
  , `NoCommentsSpecification.RatchetRecords.checkExactSyncRecord
  , `NoCommentsSpecification.RatchetRecords.checkMonotonicFileRecord
  , `NoCommentsSpecification.RatchetRecords.validateCheckRecord ]

def implModules : List Name :=
  [ `NoComments.Core
  , `NoComments.Config
  , `NoComments.RatchetCore ]

def hasMatchComponent : Name → Bool
  | .anonymous => false
  | .str parent s => s.startsWith "match_" || hasMatchComponent parent
  | .num parent _ => hasMatchComponent parent

def isExcludedImplName (userName : Name) : Bool :=
  hasMatchComponent userName ||
  match userName with
  | .str _ last =>
      last == "mk" || last == "inj" || last == "injEq" ||
      last == "rec" || last == "recOn" || last == "casesOn" ||
      last == "noConfusion" || last == "noConfusionType" ||
      last == "sizeOf_spec" || last == "elim" ||
      last == "below" || last == "ibelow" ||
      last == "brecOn" || last == "binductionOn"
  | _ => false

def implDecls (env : Environment) : CoreM (List Name) := do
  let mut acc : List Name := []
  for modName in implModules do
    let some modIdx := env.getModuleIdx? modName
      | throwError "implementation module {modName} is not imported in environment"
    let some modData := env.header.moduleData[modIdx.toNat]?
      | throwError "missing moduleData for {modName}"
    let mut modCount := 0
    for ci in modData.constants do
      match ci with
      | .defnInfo _ | .thmInfo _ | .opaqueInfo _ | .axiomInfo _ =>
        let userName := privateToUserName ci.name
        if env.isProjectionFn ci.name || userName.isInternalDetail ||
            isExcludedImplName userName then
          pure ()
        else
          unless (env.find? ci.name).isSome do
            throwError "implementation constant {ci.name} from {modName} is missing from environment"
          acc := ci.name :: acc
          modCount := modCount + 1
      | _ => pure ()
    if modCount == 0 then
      throwError "no implementation declarations found in {modName}"
  return acc.reverse

def delegatedRecordNames : List String :=
  [ "NoCommentsSpecification.CoreRecords.fingerprintRecord"
  , "NoCommentsSpecification.CoreRecords.checkTokenRecord"
  , "NoCommentsSpecification.CoreRecords.collectRangesRecord"
  , "NoCommentsSpecification.CoreRecords.missingFromRecord"
  , "NoCommentsSpecification.ConfigRecords.parseConfigRecord"
  , "NoCommentsSpecification.ConfigRecords.classifyFileRecord"
  , "NoCommentsSpecification.ConfigRecords.classifyTrackedRecord"
  , "NoCommentsSpecification.RatchetRecords.parseRatchetRecord"
  , "NoCommentsSpecification.RatchetRecords.checkExactSyncRecord"
  , "NoCommentsSpecification.RatchetRecords.checkMonotonicFileRecord"
  , "NoCommentsSpecification.RatchetRecords.validateCheckRecord" ]

def sameRecordSet (expected actual : List String) : Bool :=
  actual.length == expected.length &&
    actual.all expected.contains && expected.all actual.contains

def checkDelegationBoundary (confirmed : Confirmation.Report) : MetaM Unit := do
  let ownerId : LeanIntent.Ident := NoCommentsSpecification.Explanations.ownerId
  let agentId : LeanIntent.Ident := NoCommentsSpecification.Explanations.agentId
  let agentDelId : LeanIntent.Ident := NoCommentsSpecification.Explanations.agentDelegationId
  let expectedCount := recordNames.length + delegatedRecordNames.length
  unless confirmed.counted.length == expectedCount do
    throwError "expected {expectedCount} counted answers, got {confirmed.counted.length}"
  for (stmt, ans) in confirmed.counted do
    unless stmt.source.recorded do
      throwError "counted answer {stmt.id.toString} is missing source provenance"
    if LeanIntent.Confirmation.isRestatementAnswer ans || ans.kind != .possibility then
      unless ans.author == ⟨ownerId, none⟩ && ans.verdict == .confirmed do
        throwError "owner-level question {ans.consequence} on {ans.record} requires direct owner authority"
    else
      if let some d := ans.author.delegation then
        unless ans.author == ⟨agentId, some agentDelId⟩ && d == agentDelId &&
            ans.verdict == .confirmed && delegatedRecordNames.contains ans.record do
          throwError "delegated answer {stmt.id.toString} on {ans.record} exceeds below-owner delegation scope"
      else
        unless ans.author == ⟨ownerId, none⟩ && ans.verdict == .confirmed do
          throwError "non-delegated answer {stmt.id.toString} has unexpected authority"
  let texts ← Confirmation.Read.logTexts ``NoCommentsSpecification.OwnersLog.noCommentsOwnersLog
  for t in texts do
    let some stmt := Statement.parse t
      | throwError "unparseable statement in OwnersLog"
    if let .delegation del := stmt.body then
      let recordsOk := match del.scope.records with
        | .only rs => sameRecordSet delegatedRecordNames rs
        | _ => false
      unless del.delegator == ⟨ownerId, none⟩ && del.delegate.name == agentId &&
          recordsOk &&
          del.scope.confirm && !del.scope.decline && !del.scope.retract &&
          !del.mayPassOn do
        throwError "delegation {stmt.id.toString} exceeds confirmed below-owner-level grant"

def expectedAuditTargets : List Name :=
  [ ``NoCommentsSpecification.AdequacyCore.isFingerprint_verdicts
  , ``NoCommentsSpecification.AdequacyCore.isFingerprint_witnesses_whole
  , ``NoCommentsSpecification.AdequacyCore.isFingerprint_perInput_witnesses
  , ``NoCommentsSpecification.AdequacyCore.fingerprint_verdicts
  , ``NoCommentsSpecification.AdequacyCore.fingerprint_witnesses_whole_valid
  , ``NoCommentsSpecification.AdequacyCore.fingerprint_witnesses_whole_nonconst
  , ``NoCommentsSpecification.AdequacyCore.fpValid_perInput_witnesses
  , ``NoCommentsSpecification.AdequacyCore.distinctCommentLines_verdicts
  , ``NoCommentsSpecification.AdequacyCore.distinctCommentLines_witnesses_whole
  , ``NoCommentsSpecification.AdequacyCore.firstOutOfOrder_verdicts
  , ``NoCommentsSpecification.AdequacyCore.firstOutOfOrder_witnesses_whole ]

section ExpectedRequired

open NoCommentsSpecification.AdequacyCore
open NoCommentsSpecification.AdequacyCollect
open NoCommentsSpecification.AdequacyConfig
open NoCommentsSpecification.AdequacyRatchet
open NoCommentsSpecification.Comparison
open NoCommentsSpecification.Explanations
open NoCommentsSpecification.Refinement.Core
open NoCommentsSpecification.Refinement.Config
open NoCommentsSpecification.Refinement.Ratchet

def expectedRequired : List (Name × Name × List Name) :=
  [ (``NoCommentsSpecification.Required.isFingerprintRequired,
      ``NoCommentsSpecification.Deliverables.isFingerprintDeliverable,
      [ ``isFingerprint_o2, ``isFingerprint_o2Run, ``isFingerprint_o3
      , ``isFingerprint_o4, ``isFingerprint_o5
      , ``isFingerprint_meets_blind, ``isFingerprint_blind_meets
      , ``isFingerprint_oPair_whole
      , ``isFingerprint_perInput_pairOf, ``isFingerprint_perInput_oPair_table
      , ``isFingerprint_verdicts, ``isFingerprint_witnesses_whole
      , ``isFingerprint_perInput_witnesses, ``isFingerprint_meets_iff
      , ``isFingerprint_refuses_empty, ``isFingerprint_accepts_zero
      , ``isFingerprint_meets, ``isFingerprint_fulfilled ])
  , (``NoCommentsSpecification.Required.fingerprintRequired,
      ``NoCommentsSpecification.Deliverables.fingerprintDeliverable,
      [ ``fingerprint_o2, ``fingerprint_o2Run, ``fingerprint_o3
      , ``fingerprint_o4, ``fingerprint_o5
      , ``fingerprint_meets_blind, ``fingerprint_blind_meets
      , ``fingerprint_not_o5_eq
      , ``fingerprint_oPair_whole, ``fpValid_perInput_pairOf
      , ``fpValid_perInput_witnesses, ``fingerprint_verdicts
      , ``fingerprint_witnesses_whole_valid, ``fingerprint_witnesses_whole_nonconst
      , ``fingerprint_meets_iff, ``NoCommentsSpecification.Explanations.fingerprint_nonconstant
      , ``NoCommentsSpecification.Refinement.Core.fingerprint_nonconstant, ``fingerprint_allows_zero_empty
      , ``fingerprint_meets, ``fingerprint_fulfilled ])
  , (``NoCommentsSpecification.Required.checkTokenRequired,
      ``NoCommentsSpecification.Deliverables.checkTokenDeliverable,
      [ ``checkToken_o2, ``checkToken_o2Run, ``checkToken_o3
      , ``checkToken_o4, ``checkToken_o5
      , ``checkToken_separates_blind, ``checkToken_blind_separates
      , ``checkToken_not_o5_eq
      , ``checkToken_interim_const_fails, ``checkToken_healthy_owed
      , ``token_healthy_nonempty, ``token_healthy_and_refusal_disjoint
      , ``checkToken_negative_external_model, ``checkToken_oPair_whole
      , ``checkToken_perInput_pairOf, ``checkToken_perInput_table_attack
      , ``diff_checkToken_identMismatch, ``checkToken_healthy_entailment
      , ``checkToken_refuses_raw_opener, ``checkToken_allows_custom_error
      , ``checkToken_meets, ``checkToken_fulfilled ])
  , (``NoCommentsSpecification.Required.collectRangesRequired,
      ``NoCommentsSpecification.Deliverables.collectRangesDeliverable,
      [ ``collectRanges_o2, ``collectRanges_o2Run, ``collectRanges_o3
      , ``collectRanges_o4, ``collectRanges_o5
      , ``collectRanges_separates_blind, ``collectRanges_blind_separates
      , ``collectRanges_not_o5_eq
      , ``collectRanges_healthy_owed, ``collectRanges_healthy_nonempty
      , ``collectRefusal_contradicts_healthy, ``collectRanges_negative_external_model
      , ``collect_reason_classified, ``collectRanges_oPair_whole
      , ``collectRanges_perInput_pairOf, ``collectRanges_perInput_table_attack
      , ``collectRanges_interim_const_fails, ``diff_collectRanges_plainDocComment
      , ``collectRanges_healthy_entailment, ``collectRanges_exact_scanner
      , ``collectRanges_allows_custom_error, ``collectRanges_rangesStep
      , ``collectRanges_new_span_fingerprint, ``collectRanges_meets
      , ``collectRanges_fulfilled ])
  , (``NoCommentsSpecification.Required.sourceOrderRequired,
      ``NoCommentsSpecification.Deliverables.sourceOrderDeliverable,
      [ ``sourceOrder_o2, ``sourceOrder_o2Run, ``sourceOrder_o3
      , ``sourceOrder_o4, ``sourceOrder_o5
      , ``sourceOrder_meets_blind, ``sourceOrder_blind_meets
      , ``sourceOrder_interim_const_fails
      , ``sourceOrder_oPair_whole, ``sourceOrder_meets_iff
      , ``sourceOrder_members_recorded, ``sourceOrder_meets
      , ``sourceOrder_fulfilled ])
  , (``NoCommentsSpecification.Required.distinctCommentLinesRequired,
      ``NoCommentsSpecification.Deliverables.distinctCommentLinesDeliverable,
      [ ``distinctCommentLines_o2, ``distinctCommentLines_o2Run, ``distinctCommentLines_o3
      , ``distinctCommentLines_o4, ``distinctCommentLines_o5
      , ``distinctCommentLines_separates_blind, ``distinctCommentLines_blind_separates
      , ``distinctCommentLines_oPair_whole, ``distinct_perInput_pairOf
      , ``distinct_perInput_oPair_table, ``distinctCommentLines_verdicts
      , ``distinctCommentLines_witnesses_whole, ``distinctLines_equiv_of_pos
      , ``diff_distinctLines_zero_line, ``distinctCommentLines_empty_zero
      , ``distinctCommentLines_meets, ``distinctCommentLines_fulfilled ])
  , (``NoCommentsSpecification.Required.firstOutOfOrderRequired,
      ``NoCommentsSpecification.Deliverables.firstOutOfOrderDeliverable,
      [ ``firstOutOfOrder_o2, ``firstOutOfOrder_o2Run, ``firstOutOfOrder_o3
      , ``firstOutOfOrder_o4, ``firstOutOfOrder_o5
      , ``firstOutOfOrder_meets_blind, ``firstOutOfOrder_blind_meets
      , ``firstOutOfOrder_oPair_whole, ``firstOutOfOrder_verdicts
      , ``firstOutOfOrder_witnesses_whole, ``firstOutOfOrder_meets_iff
      , ``firstOutOfOrder_nil_none, ``firstOutOfOrder_meets
      , ``firstOutOfOrder_fulfilled ])
  , (``NoCommentsSpecification.Required.sortFingerprintsRequired,
      ``NoCommentsSpecification.Deliverables.sortFingerprintsDeliverable,
      [ ``sortFingerprints_o2, ``sortFingerprints_o2Run, ``sortFingerprints_o3
      , ``sortFingerprints_o4, ``sortFingerprints_o5
      , ``sortFingerprints_meets_blind, ``sortFingerprints_blind_meets
      , ``sortFingerprints_interim_const_fails, ``sortFingerprints_oPair_whole
      , ``sortFingerprints_meets_iff, ``sortFingerprints_sorted
      , ``sortFingerprints_meets, ``sortFingerprints_fulfilled ])
  , (``NoCommentsSpecification.Required.missingFromRequired,
      ``NoCommentsSpecification.Deliverables.missingFromDeliverable,
      [ ``missingFrom_o2, ``missingFrom_o2Run, ``missingFrom_o3
      , ``missingFrom_o4, ``missingFrom_o5
      , ``missingFrom_meets_blind, ``missingFrom_blind_meets
      , ``missingFrom_not_o5_eq
      , ``missingFrom_interim_degenerate, ``missingFrom_oPair_whole
      , ``missingFrom_meets_iff, ``missingFrom_self_empty
      , ``missingFrom_allows_unsorted_output, ``missingFrom_meets
      , ``missingFrom_fulfilled ])
  , (``NoCommentsSpecification.Required.parseConfigRequired,
      ``NoCommentsSpecification.Deliverables.parseConfigDeliverable,
      [ ``parseConfig_o2, ``parseConfig_o2Run, ``parseConfig_o3
      , ``parseConfig_o4, ``parseConfig_o5
      , ``parseConfig_separates_blind, ``parseConfig_blind_separates
      , ``parseConfig_not_o5_eq
      , ``parseConfig_oPair_whole, ``parseConfig_perInput_pairOf
      , ``parseConfig_perInput_table_attack, ``parseConfig_interim_const_fails
      , ``parseConfig_healthy_nonempty, ``parseConfig_healthy_owed
      , ``validConfigJson_and_refusal_disjoint
      , ``parseConfig_negative_external_model, ``parseConfig_reason_classified
      , ``diff_parseConfig_cleanCtrl, ``parseConfig_healthy_entailment
      , ``parseConfig_allows_custom_error, ``parseConfigJson_meets
      , ``parseConfigJson_fulfilled ])
  , (``NoCommentsSpecification.Required.classifyFileRequired,
      ``NoCommentsSpecification.Deliverables.classifyFileDeliverable,
      [ ``classifyFile_o2, ``classifyFile_o2Run, ``classifyFile_o3
      , ``classifyFile_o4, ``classifyFile_o5
      , ``classifyFile_separates_blind, ``classifyFile_blind_separates
      , ``classifyFile_not_o5_eq
      , ``classifyFile_oPair_whole, ``classifyFile_perInput_pairOf
      , ``classifyFile_perInput_table_attack, ``classifyFile_interim_const_fails
      , ``classifyFile_healthy_nonempty, ``classifyFile_healthy_owed
      , ``classifyFile_negative_external_model, ``classifyFile_reason_classified
      , ``diff_classifyFile_segmentPrefix, ``classifyFile_healthy_entailment
      , ``classifyFile_allows_custom_error, ``classifyFile_meets
      , ``classifyFile_fulfilled ])
  , (``NoCommentsSpecification.Required.classifyTrackedRequired,
      ``NoCommentsSpecification.Deliverables.classifyTrackedDeliverable,
      [ ``classifyTracked_o2, ``classifyTracked_o2Run, ``classifyTracked_o3
      , ``classifyTracked_o4, ``classifyTracked_o5
      , ``classifyTracked_separates_blind, ``classifyTracked_blind_separates
      , ``classifyTracked_not_o5_eq
      , ``classifyTracked_oPair_whole, ``classifyTracked_perInput_pairOf
      , ``classifyTracked_perInput_table_attack, ``classifyTracked_interim_const_fails
      , ``classifyTracked_healthy_nonempty, ``classifyTracked_healthy_owed
      , ``classifyTracked_negative_external_model, ``classifyTracked_reason_classified
      , ``classifyTracked_healthy_entailment, ``classifyTracked_allows_custom_error
      , ``classifyTrackedFiles_meets, ``classifyTrackedFiles_fulfilled ])
  , (``NoCommentsSpecification.Required.analyzeCommentsRequired,
      ``NoCommentsSpecification.Deliverables.analyzeCommentsDeliverable,
      [ ``analyzeComments_o2, ``analyzeComments_o2Run, ``analyzeComments_o3
      , ``analyzeComments_o4, ``analyzeComments_o5
      , ``analyzeComments_separates_blind, ``analyzeComments_blind_separates
      , ``analyzeComments_oPair_whole, ``analyzeComments_perInput_pairOf
      , ``analyzeComments_perInput_table_attack, ``analyzeComments_interim_const_fails
      , ``analyzeComments_equiv_of_pos, ``analyzeComments_preserves_file
      , ``analyzeComments_meets, ``analyzeComments_fulfilled ])
  , (``NoCommentsSpecification.Required.parseRatchetRequired,
      ``NoCommentsSpecification.Deliverables.parseRatchetDeliverable,
      [ ``parseRatchet_o2, ``parseRatchet_o2Run, ``parseRatchet_o3
      , ``parseRatchet_o4, ``parseRatchet_o5
      , ``parseRatchet_separates_blind, ``parseRatchet_blind_separates
      , ``parseRatchet_not_o5_eq
      , ``parseRatchet_oPair_whole, ``parseRatchet_perInput_pairOf
      , ``parseRatchet_perInput_table_attack, ``parseRatchet_interim_const_fails
      , ``parseRatchet_healthy_nonempty, ``parseRatchet_healthy_owed
      , ``validRatchetJson_and_refusal_disjoint
      , ``parseRatchet_negative_external_model, ``parseRatchet_reason_classified
      , ``parseRatchet_healthy_entailment, ``parseRatchet_allows_custom_error
      , ``parseRatchetJson_meets, ``parseRatchetJson_fulfilled ])
  , (``NoCommentsSpecification.Required.checkExactSyncRequired,
      ``NoCommentsSpecification.Deliverables.checkExactSyncDeliverable,
      [ ``checkExactSync_o2, ``checkExactSync_o2Run, ``checkExactSync_o3
      , ``checkExactSync_o4, ``checkExactSync_o5
      , ``checkExactSync_meets_blind, ``checkExactSync_blind_meets
      , ``checkExactSync_not_o5_eq
      , ``checkExactSync_oPair_whole, ``checkExactSync_perInput_pairOf
      , ``checkExactSync_perInput_table_attack, ``checkExactSync_interim_const_fails
      , ``checkExactSync_healthy_nonempty, ``checkExactSync_healthy_owed
      , ``checkExactSync_negative_external_model, ``checkExactSync_meets_iff
      , ``checkExactSync_accepts_sync, ``checkExactSync_allows_custom_error
      , ``checkExactSync_meets, ``checkExactSync_fulfilled ])
  , (``NoCommentsSpecification.Required.checkMonotonicFileRequired,
      ``NoCommentsSpecification.Deliverables.checkMonotonicFileDeliverable,
      [ ``checkMonotonicFile_o2, ``checkMonotonicFile_o2Run, ``checkMonotonicFile_o3
      , ``checkMonotonicFile_o4, ``checkMonotonicFile_o5
      , ``checkMonotonicFile_meets_blind, ``checkMonotonicFile_blind_meets
      , ``checkMonotonicFile_not_o5_eq
      , ``checkMonotonicFile_oPair_whole, ``checkMonotonicFile_perInput_pairOf
      , ``checkMonotonicFile_perInput_table_attack, ``checkMonotonicFile_interim_const_fails
      , ``checkMonotonicFile_healthy_nonempty, ``checkMonotonicFile_healthy_owed
      , ``checkMonotonicFile_negative_external_model, ``checkMonotonicFile_meets_iff
      , ``checkMonotonicFile_accepts_monotonic, ``checkMonotonicFile_allows_custom_error
      , ``checkMonotonicFile_meets, ``checkMonotonicFile_fulfilled ])
  , (``NoCommentsSpecification.Required.validateCheckRequired,
      ``NoCommentsSpecification.Deliverables.validateCheckDeliverable,
      [ ``validateCheck_o2, ``validateCheck_o2Run, ``validateCheck_o3
      , ``validateCheck_o4, ``validateCheck_o5
      , ``validateCheck_separates_blind, ``validateCheck_blind_separates
      , ``validateCheck_not_o5_eq
      , ``validateCheck_oPair_whole, ``validateCheck_perInput_pairOf
      , ``validateCheck_perInput_table_attack, ``validateCheck_interim_const_fails
      , ``validateCheck_healthy_nonempty, ``validateCheck_healthy_owed
      , ``validateOk_and_refusal_disjoint
      , ``validateCheck_negative_external_model, ``validateCheck_reason_classified
      , ``validateCheck_equiv_of_nodup, ``diff_validateCheck_duplicate_file
      , ``validateCheck_healthy_entailment, ``validateCheck_allows_custom_error
      , ``validateCheck_meets, ``validateCheck_fulfilled ]) ]

end ExpectedRequired

def checkAuditTargets (actual : List Name) : MetaM Unit := do
  for tgt in expectedAuditTargets do
    unless actual.contains tgt do
      throwError "missing expected CodeAudit target: {tgt}"
  for tgt in actual do
    unless expectedAuditTargets.contains tgt do
      throwError "unexpected CodeAudit target: {tgt}"
  unless actual.length == expectedAuditTargets.length do
    throwError "CodeAudit target count mismatch: expected {expectedAuditTargets.length}, got {actual.length}"

def checkRequiredMembership (built : Array Name)
    (actual : List (Name × Implementation.Constant)) : MetaM Unit := do
  let expectedEntries := expectedRequired.map Prod.fst
  let expectedDelivs := expectedRequired.map (·.2.1)
  unless expectedDelivs.Nodup do
    throwError "duplicate deliverable in expectedRequired"
  let builtDelivs ← Confirmation.Read.declaredIn built ``LeanIntent.Deliverable
  unless (builtDelivs.qsort Name.lt).toList == (expectedDelivs.toArray.qsort Name.lt).toList do
    throwError "built deliverables mismatch expectedRequired deliverables"
  for (r, _) in actual do
    unless expectedEntries.contains r do
      throwError "unexpected Required entry in report: {r}"
  for (reqName, delivName, expectedThms) in expectedRequired do
    let ci ← getConstInfo reqName
    let reqType ← LeanIntent.Render.readWhnf ci.type
    unless reqType.isAppOfArity ``LeanIntent.Required 2 do
      throwError "{reqName} does not have type LeanIntent.Required <deliverable>"
    unless reqType.appArg!.consumeMData.isConstOf delivName do
      throwError "{reqName} is bound to wrong deliverable (expected {delivName})"
    unless expectedThms.Nodup do
      throwError "duplicate theorem in expectedRequired for {reqName}"
    let foundThms := actual.filterMap fun (r, c) => if r == reqName then some c.name else none
    for thm in expectedThms do
      unless foundThms.contains thm do
        throwError "missing required theorem {thm} under {reqName}"
    for thm in foundThms do
      unless expectedThms.contains thm do
        throwError "unexpected required theorem {thm} under {reqName}"
    unless foundThms.length == expectedThms.length do
      throwError "required theorem count mismatch under {reqName}: expected {expectedThms.length}, got {foundThms.length}"

def expectedAxiomTargets : Nat := 1362

def specCheckTargets (env : Environment) : List Name :=
  env.constants.fold (init := []) fun acc n ci =>
    let s := n.toString
    if s.startsWith "NoCommentsSpecification." && !n.isInternal then
      match ci with
      | .defnInfo _ | .thmInfo _ => n :: acc
      | _ => acc
    else acc

def checkConstantAxioms (n : Name) : CoreM Unit := do
  let axioms ← collectAxioms n
  for ax in axioms do
    unless allowedAxioms.contains ax do
      throwError "disallowed axiom {ax} used by {n}"

def checkAxioms (built : Array Name) : CoreM Nat := do
  let env ← getEnv
  let targets := specCheckTargets env
  unless targets.length == expectedAxiomTargets do
    throwError "axiom target count mismatch: expected {expectedAxiomTargets}, got {targets.length}"
  for n in targets do
    checkConstantAxioms n
  for modName in built do
    let some modIdx := env.getModuleIdx? modName
      | throwError "built specification module {modName} is not imported in environment"
    let some modData := env.header.moduleData[modIdx.toNat]?
      | throwError "missing moduleData for {modName}"
    for ci in modData.constants do
      match ci with
      | .defnInfo _ | .thmInfo _ =>
        checkConstantAxioms ci.name
      | .axiomInfo _ =>
        throwError "disallowed axiom declaration {ci.name} in {modName}"
      | .opaqueInfo _ =>
        throwError "disallowed opaque declaration {ci.name} in {modName}"
      | _ => pure ()
  pure targets.length

def hasCodeAuditTarget (ci : ConstantInfo) : Bool :=
  let consts := ci.type.getUsedConstants
  consts.contains ``LeanIntent.Verdicts ||
    consts.contains ``LeanIntent.WitnessVerdicts ||
    consts.contains ``LeanIntent.HasCode ||
    consts.contains ``LeanIntent.ExactCode

def loadLibModules (pkgDir : System.FilePath) (libName : Name) : IO (Array Name) := do
  let out ← IO.Process.output {
    cmd := "lake"
    args := #["query", "--json", s!"@/{libName}:modules"]
    cwd := some pkgDir
  }
  unless out.exitCode == 0 do
    throw <| IO.userError s!"lake query failed for {libName} in {pkgDir}:\n{out.stderr}"
  match Required.Read.queryModules out.stdout with
  | .ok ms =>
    if ms.isEmpty then
      throw <| IO.userError s!"lake query returned zero modules for {libName} in {pkgDir}"
    return ms
  | .error err => throw <| IO.userError s!"invalid lake module list for {libName}: {err}"

def loadPackages (cwd parentDir : System.FilePath) : IO (Lake.Package × Lake.Package) := do
  let (elan?, lean?, lake?) ← Lake.findInstall?
  let some lean := lean? | throw <| IO.userError "Lake found no Lean installation"
  let some lake := lake? | throw <| IO.userError "Lake found no Lake installation"
  let lakeEnv ← match ← (Lake.Env.compute lake lean elan?).toBaseIO with
    | .ok e => pure e
    | .error err => throw <| IO.userError err
  let some parentPkg ← (Lake.loadPackage {
    lakeEnv, wsDir := parentDir, relConfigFile := "lakefile.toml", configLang? := some .toml
  }).toBaseIO
    | throw <| IO.userError s!"Lake could not load {parentDir / "lakefile.toml"}"
  let some specPkg ← (Lake.loadPackage {
    lakeEnv, wsDir := cwd, relConfigFile := "lakefile.toml", configLang? := some .toml
  }).toBaseIO
    | throw <| IO.userError s!"Lake could not load {cwd / "lakefile.toml"}"
  return (parentPkg, specPkg)

structure ProjectModule where
  name : Name
  leanFile : System.FilePath
  oleanFile : System.FilePath
  deriving BEq, Repr

structure NeedsKind where
  isExported : Bool
  isMeta : Bool
  deriving Inhabited, BEq, Repr, Hashable

namespace NeedsKind

abbrev priv : NeedsKind := { isExported := false, isMeta := false }
abbrev pub : NeedsKind := { isExported := true, isMeta := false }
abbrev metaPriv : NeedsKind := { isExported := false, isMeta := true }
abbrev metaPub : NeedsKind := { isExported := true, isMeta := true }

def all : Array NeedsKind := #[pub, priv, metaPub, metaPriv]

def ofImport (imp : Import) : NeedsKind :=
  { isExported := imp.isExported, isMeta := imp.isMeta }

end NeedsKind

structure ModBitset where
  toNat : Nat := 0
  deriving Inhabited, DecidableEq

namespace ModBitset

def insert (s : ModBitset) (i : Nat) : ModBitset :=
  { toNat := s.toNat ||| (1 <<< i) }

def union (a b : ModBitset) : ModBitset :=
  { toNat := a.toNat ||| b.toNat }

def inter (a b : ModBitset) : ModBitset :=
  { toNat := a.toNat &&& b.toNat }

def sub (a b : ModBitset) : ModBitset :=
  { toNat := a.toNat ^^^ (a.toNat &&& b.toNat) }

def has (s : ModBitset) (i : Nat) : Bool :=
  s.toNat.testBit i

def isEmpty (s : ModBitset) : Bool :=
  s.toNat == 0

end ModBitset

structure ModNeeds where
  pub : ModBitset := {}
  priv : ModBitset := {}
  metaPub : ModBitset := {}
  metaPriv : ModBitset := {}
  deriving Inhabited

namespace ModNeeds

def get (n : ModNeeds) (k : NeedsKind) : ModBitset :=
  match k.isExported, k.isMeta with
  | true, false => n.pub
  | false, false => n.priv
  | true, true => n.metaPub
  | false, true => n.metaPriv

def set (n : ModNeeds) (k : NeedsKind) (s : ModBitset) : ModNeeds :=
  match k.isExported, k.isMeta with
  | true, false => { n with pub := s }
  | false, false => { n with priv := s }
  | true, true => { n with metaPub := s }
  | false, true => { n with metaPriv := s }

def unionKind (n : ModNeeds) (k : NeedsKind) (s : ModBitset) : ModNeeds :=
  n.set k (ModBitset.union (n.get k) s)

def insert (n : ModNeeds) (k : NeedsKind) (i : Nat) : ModNeeds :=
  n.set k ((n.get k).insert i)

def has (n : ModNeeds) (k : NeedsKind) (i : Nat) : Bool :=
  (n.get k).has i

def allFlat (n : ModNeeds) : ModBitset :=
  n.pub.union (n.priv.union (n.metaPub.union n.metaPriv))

def hasExclusiveNeed (cov other needs : ModNeeds) : Bool :=
  let pubNew := (cov.pub.inter needs.pub).sub other.pub
  let privCov := cov.priv.union cov.pub
  let privOther := other.priv.union other.pub
  let privNew := (privCov.inter needs.priv).sub privOther
  let mPubNew := (cov.metaPub.inter needs.metaPub).sub other.metaPub
  let mPrivCov := cov.metaPriv.union cov.metaPub
  let mPrivOther := other.metaPriv.union other.metaPub
  let mPrivNew := (mPrivCov.inter needs.metaPriv).sub mPrivOther
  !pubNew.isEmpty || !privNew.isEmpty || !mPubNew.isEmpty || !mPrivNew.isEmpty

end ModNeeds

def addTransitiveImps (transImps : ModNeeds) (imp : Import) (j : Nat) (impTransImps : ModNeeds) :
    ModNeeds := Id.run do
  let mut t := transImps
  if imp.isExported && !imp.isMeta then
    t := t.insert .pub j |>.unionKind .pub impTransImps.pub
  if !imp.isExported && !imp.isMeta then
    t := t.insert .priv j |>.unionKind .priv impTransImps.pub
    if imp.importAll then
      t := t.unionKind .priv (impTransImps.pub.union impTransImps.priv)
  if imp.isExported then
    t := t.unionKind .metaPub impTransImps.metaPub
    if imp.isMeta then
      t := t.insert .metaPub j |>.unionKind .metaPub (impTransImps.pub.union impTransImps.metaPub)
  if !imp.isExported then
    if imp.isMeta then
      t := t.insert .metaPriv j |>.unionKind .metaPriv (impTransImps.pub.union impTransImps.metaPub)
    if imp.importAll then
      t := t.unionKind .metaPriv (impTransImps.metaPub.union impTransImps.metaPriv)
    else
      t := t.unionKind .metaPriv impTransImps.metaPub
  return t

def isDeclMeta' (env : Environment) (declName : Name) : Bool :=
  let inferFor :=
    match declName with
    | .str parent s =>
      if s.startsWith "match_" || s == "_unsafe_rec" then parent else declName
    | _ => declName
  isMarkedMeta env inferFor || isDeclMeta env inferFor

def allowedUnusedImports : List (Name × Import) :=
  [ (`NoCommentsSpecification, { module := `NoCommentsSpecification.OwnersLog, isExported := true })
  , (`NoCommentsSpecification, { module := `NoCommentsSpecification.Implementations, isExported := true })
  , (`NoCommentsSpecification, { module := `NoCommentsSpecification.Required, isExported := true })
  , (`NoCommentsSpecification, { module := `NoCommentsSpecification.Execution, isExported := true })
  , (`NoComments.TestListing, { module := `Lake.CLI.Error, isExported := false, isMeta := true })
  , (`NoComments.TestListing, { module := `Lake.Load.Package, isExported := false, isMeta := true })
  , (`NoComments.TestListing, { module := `Lake.Util.IO, isExported := false, isMeta := true }) ]

def addDiscoveredModule (map : Std.HashMap Name ProjectModule) (pm : ProjectModule) :
    IO (Std.HashMap Name ProjectModule) := do
  match map[pm.name]? with
  | none => return map.insert pm.name pm
  | some prev =>
    if prev == pm then
      return map
    else
      throw <| IO.userError s!"conflicting Lake discovery for module {pm.name}: {repr prev} vs {repr pm}"

def collectPackageModules (pkgDir : System.FilePath) (pkg : Lake.Package)
    (acc : Std.HashMap Name ProjectModule) : IO (Std.HashMap Name ProjectModule) := do
  if pkg.leanLibs.isEmpty then
    throw <| IO.userError s!"Lake package in {pkgDir} has no lean_lib targets"
  if pkg.leanExes.isEmpty then
    throw <| IO.userError s!"Lake package in {pkgDir} has no lean_exe targets"
  let mut acc := acc
  for lib in pkg.leanLibs do
    let mods ← loadLibModules pkgDir lib.name
    for modName in mods do
      let pm : ProjectModule := {
        name := modName
        leanFile := Lean.modToFilePath lib.srcDir modName "lean"
        oleanFile := Lean.modToFilePath pkg.leanLibDir modName "olean"
      }
      acc ← addDiscoveredModule acc pm
  for exe in pkg.leanExes do
    let root := exe.root
    let pm : ProjectModule := {
      name := root.name
      leanFile := root.leanFile
      oleanFile := root.oleanFile
    }
    acc ← addDiscoveredModule acc pm
  return acc

def listGitTrackedLeanFiles (repoRoot : System.FilePath) : IO (Array System.FilePath) := do
  let topOut ← IO.Process.output {
    cmd := "git"
    args := #["-C", repoRoot.toString, "rev-parse", "--show-toplevel"]
  }
  unless topOut.exitCode == 0 do
    throw <| IO.userError s!"git rev-parse failed in {repoRoot}: {topOut.stderr}"
  let canonicalRepo ← IO.FS.realPath repoRoot
  let canonicalTop ← IO.FS.realPath (System.FilePath.mk topOut.stdout.trimAscii.toString)
  unless canonicalRepo == canonicalTop do
    throw <| IO.userError s!"expected git root {canonicalRepo}, got {canonicalTop}"
  let out ← IO.Process.output {
    cmd := "git"
    args := #["-C", canonicalRepo.toString, "ls-files", "--full-name", "-z", "--", "*.lean"]
  }
  unless out.exitCode == 0 do
    throw <| IO.userError s!"git ls-files failed in {canonicalRepo}: {out.stderr}"
  let rels := ((out.stdout.splitOn "\x00").filter (· != "")).toArray
  if rels.isEmpty then
    throw <| IO.userError s!"git ls-files returned zero Lean files in {canonicalRepo}"
  let mut outPaths : Array System.FilePath := #[]
  for rel in rels do
    outPaths := outPaths.push (← IO.FS.realPath (canonicalRepo / rel))
  return outPaths

def discoverProjectModules (cwd parentDir : System.FilePath)
    (parentPkg specPkg : Lake.Package) : IO (Std.HashMap Name ProjectModule) := do
  let mut mods : Std.HashMap Name ProjectModule := {}
  mods ← collectPackageModules parentDir parentPkg mods
  mods ← collectPackageModules cwd specPkg mods
  if mods.isEmpty then
    throw <| IO.userError "discovered zero project modules"
  let mut discoveredFiles : Std.HashSet String := {}
  for (_, pm) in mods do
    unless ← pm.leanFile.pathExists do
      throw <| IO.userError s!"missing source file for module {pm.name}: {pm.leanFile}"
    unless ← pm.oleanFile.pathExists do
      throw <| IO.userError s!"missing .olean for module {pm.name}: {pm.oleanFile} (build all root and specification libraries before running spec-check)"
    let foundOlean ← findOLean pm.name
    let realFound ← IO.FS.realPath foundOlean
    let realExpected ← IO.FS.realPath pm.oleanFile
    unless realFound == realExpected do
      throw <| IO.userError s!"findOLean mismatch for {pm.name}: resolved {realFound}, expected {realExpected}"
    let realSrc ← IO.FS.realPath pm.leanFile
    discoveredFiles := discoveredFiles.insert realSrc.toString
  let trackedFiles ← listGitTrackedLeanFiles parentDir
  let mut trackedSet : Std.HashSet String := {}
  for f in trackedFiles do
    trackedSet := trackedSet.insert f.toString
    unless discoveredFiles.contains f.toString do
      throw <| IO.userError s!"tracked Lean file is not covered by any Lake library or executable: {f}"
  for (_, pm) in mods do
    let realSrc ← IO.FS.realPath pm.leanFile
    unless trackedSet.contains realSrc.toString do
      throw <| IO.userError s!"discovered Lake module {pm.name} is not tracked in git: {realSrc}"
  return mods

def parseSourceHeader (pm : ProjectModule) : IO (Bool × Bool × Array Import × Array Import) := do
  let text ← IO.FS.readFile pm.leanFile
  let ictx := Parser.mkInputContext text pm.leanFile.toString
  let (hdr, _, msgs) ← Parser.parseHeader ictx
  if msgs.hasErrors then
    let rendered ← msgs.toList.mapM (·.toString)
    throw <| IO.userError s!"header parse error in {pm.leanFile}:\n{String.join rendered}"
  let hstx : Elab.HeaderSyntax := ⟨hdr⟩
  let hasPrelude := !hdr.raw[1].isNone
  return (hstx.isModule, hasPrelude, hstx.imports false, hstx.imports true)

def formatImport (isModule : Bool) (imp : Import) : String :=
  if isModule then
    toString imp
  else
    s!"import {imp.module}"

def checkImportDuplicates (modName : Name) (isModule hasPrelude : Bool)
    (explicitImports : Array Import) : Array String := Id.run do
  let mut findings : Array String := #[]
  let mut seenExact : Std.HashSet Import := {}
  let mut seenMod : Std.HashSet Name := {}
  for imp in explicitImports do
    let shown := formatImport isModule imp
    if !hasPrelude && imp.module == `Init then
      findings := findings.push s!"{modName}: redundant explicit import `{shown}` (already imported without `prelude`)"
    if seenExact.contains imp then
      findings := findings.push s!"{modName}: duplicate direct import `{shown}`"
    else
      seenExact := seenExact.insert imp
      if !isModule then
        if seenMod.contains imp.module then
          findings := findings.push s!"{modName}: duplicate direct import of module `{imp.module}`"
        else
          seenMod := seenMod.insert imp.module
  if isModule then
    for h1 : idx1 in *...explicitImports.size do
      let imp1 := explicitImports[idx1]
      let mut reportedSubsumed := false
      for h2 : idx2 in *...explicitImports.size do
        if !reportedSubsumed && idx1 != idx2 then
          let imp2 := explicitImports[idx2]
          if imp1.module == imp2.module && imp1.isMeta == imp2.isMeta &&
              !imp1.isExported && !imp1.importAll &&
              (imp2.isExported || imp2.importAll) then
            findings := findings.push s!"{modName}: direct import `{imp1}` is subsumed by `{imp2}`"
            reportedSubsumed := true
  return findings

def analyzeRootEnv (env : Environment)
    (projectMods : Std.HashMap Name ProjectModule)
    (allowSet : Std.HashSet (Name × Import))
    (checked : Std.HashSet Name)
    (usedAllow : Std.HashSet (Name × Import))
    (findings : Array String)
    (rootMod : Name) :
    IO (Std.HashSet Name × Std.HashSet (Name × Import) × Array String) := do
  let nMods := env.header.moduleData.size
  unless nMods == env.header.moduleNames.size do
    throw <| IO.userError s!"inconsistent moduleData/moduleNames length while inspecting {rootMod}"
  let mut indirect : Std.HashMap Name (Array ModuleIdx) := {}
  for i in 0...nMods do
    for e in getIndirectModUses env i do
      indirect := indirect.alter e.declName (·.getD #[] |>.push i)
  let mut reserved : Std.HashSet Name := {}
  for (c, _) in env.constants do
    if isReservedName env c then
      reserved := reserved.insert c
  let mut transDeps : Array ModNeeds := #[]
  let mut flatTrans : Array ModBitset := #[]
  let mut allTrans : Array ModBitset := #[]
  for i in 0...nMods do
    let some mod := env.header.moduleData[i]?
      | throw <| IO.userError s!"missing moduleData at index {i} while inspecting {rootMod}"
    let mut t : ModNeeds := {}
    let mut f : ModBitset := {}
    let mut a : ModBitset := {}
    let some modNameI := env.header.moduleNames[i]?
      | throw <| IO.userError s!"missing moduleName at index {i} while inspecting {rootMod}"
    for imp in mod.imports do
      let some jIdx := env.getModuleIdx? imp.module
        | throw <| IO.userError s!"unreadable module graph: missing import {imp.module} of {modNameI}"
      let j := jIdx.toNat
      let some tj := transDeps[j]?
        | throw <| IO.userError s!"non-topological import order: {modNameI} imports {imp.module} ({j} >= {transDeps.size})"
      let some fj := flatTrans[j]?
        | throw <| IO.userError s!"missing flatTrans for {imp.module}"
      let some aj := allTrans[j]?
        | throw <| IO.userError s!"missing allTrans for {imp.module}"
      t := addTransitiveImps t imp j tj
      f := f.insert j |>.union fj
      if imp.importAll then
        a := a.insert j |>.union aj
    transDeps := transDeps.push t
    flatTrans := flatTrans.push f
    allTrans := allTrans.push a
  let mut revMods : ModBitset := {}
  for i in 0...nMods do
    if isExtraRevModUse env i then
      revMods := revMods.insert i
  let mut checked := checked
  let mut usedAllow := usedAllow
  let mut findings := findings
  for i in 0...nMods do
    let some modName := env.header.moduleNames[i]?
      | throw <| IO.userError s!"missing moduleName at index {i}"
    let some pm := projectMods[modName]? | continue
    if checked.contains pm.name then continue
    checked := checked.insert pm.name
    let some mod := env.header.moduleData[i]?
      | throw <| IO.userError s!"missing moduleData for {pm.name}"
    let (srcIsModule, hasPrelude, explicitImports, expectedImports) ← parseSourceHeader pm
    if srcIsModule then
      let privFile := Lean.OLeanLevel.private.adjustFileName pm.oleanFile
      unless ← privFile.pathExists do
        throw <| IO.userError s!"missing .olean.private for module {pm.name}: {privFile}"
    unless mod.isModule == srcIsModule do
      throw <| IO.userError s!"stale .olean for {pm.name}: header isModule={srcIsModule} disagrees with .olean isModule={mod.isModule}"
    unless mod.imports == expectedImports do
      throw <| IO.userError s!"stale .olean for {pm.name}: source header imports disagree with compiled .olean imports"
    findings := findings ++ checkImportDuplicates pm.name srcIsModule hasPrelude explicitImports
    let some transI := transDeps[i]?
      | throw <| IO.userError s!"missing transDeps for {pm.name}"
    let some flatI := flatTrans[i]?
      | throw <| IO.userError s!"missing flatTrans for {pm.name}"
    let mut needs : ModNeeds := {}
    let visitExpr (k : NeedsKind) (e : Expr) (acc : ModNeeds) : ModNeeds :=
      e.foldConsts acc fun c acc => Id.run do
        if reserved.contains c then return acc
        let c :=
          match c with
          | .str parent s => if s.startsWith "_simp_" then parent else c
          | _ => c
        let mut acc := acc
        if let some jIdx := env.getModuleIdxFor? c then
          let j := jIdx.toNat
          let k' := { k with isMeta := k.isMeta && !isDeclMeta' env c }
          if j != i then
            acc := acc.insert k' j
            for indMod in indirect[c]?.getD #[] do
              let ind := indMod.toNat
              if mod.isModule then
                if transI.has k' ind then
                  acc := acc.insert k' ind
              else
                if flatI.has ind then
                  acc := acc.insert .pub ind
        return acc
    for ci in mod.constants do
      if mod.isModule then
        let pubCI? := guard (!isPrivateName ci.name) *> (env.setExporting true).find? ci.name
        let k : NeedsKind := { isExported := pubCI?.isSome, isMeta := isDeclMeta' env ci.name }
        needs := visitExpr k ci.type needs
        if let some e := ci.value? (allowOpaque := true) then
          let kv := if k.isMeta then k else
            if pubCI?.any (·.hasValue (allowOpaque := true)) then .pub else .priv
          needs := visitExpr kv e needs
      else
        needs := visitExpr .pub ci.type needs
        if let some e := ci.value? (allowOpaque := true) then
          needs := visitExpr .pub e needs
    for use in getExtraModUses env i do
      let some jIdx := env.getModuleIdx? use.module
        | throw <| IO.userError s!"unreadable ExtraModUse module {use.module} in {pm.name}"
      let j := jIdx.toNat
      if mod.isModule then
        needs := needs.insert { isExported := use.isExported, isMeta := use.isMeta } j
      else
        needs := needs.insert .pub j
    if !revMods.isEmpty then
      for j in 0...nMods do
        if revMods.has j then
          if mod.isModule then
            for k in NeedsKind.all do
              if transI.has k j then
                needs := needs.insert { k with isMeta := false, isExported := false } j
          else
            if flatI.has j then
              needs := needs.insert .pub j
    let mut needsCone : ModBitset := needs.allFlat
    for m in 0...nMods do
      if needs.allFlat.has m then
        if let some fm := flatTrans[m]? then
          needsCone := needsCone.union fm
    let mut uniqueExplicit : Array Import := #[]
    let mut seenUnique : Std.HashSet Import := {}
    for imp in explicitImports do
      unless seenUnique.contains imp do
        seenUnique := seenUnique.insert imp
        uniqueExplicit := uniqueExplicit.push imp
    let initImports : Array Import :=
      if hasPrelude then #[]
      else #[{ module := `Init : Import }, { module := `Init, isMeta := true : Import }]
    for h1 : idx in *...uniqueExplicit.size do
      let imp := uniqueExplicit[idx]
      let some jIdx := env.getModuleIdx? imp.module
        | throw <| IO.userError s!"missing moduleIdx for direct import {imp.module} in {pm.name}"
      let j := jIdx.toNat
      let isUsed ←
        if imp.importAll then
          let mut subsumedAll := false
          for h2 : idx2 in *...uniqueExplicit.size do
            if idx2 != idx then
              let imp2 := uniqueExplicit[idx2]
              if imp2.importAll then
                if let some j2Idx := env.getModuleIdx? imp2.module then
                  if let some a2 := allTrans[j2Idx.toNat]? then
                    if a2.has j then
                      subsumedAll := true
          let some aj := allTrans[j]?
            | throw <| IO.userError s!"missing allTrans for {imp.module}"
          let allCov := (({} : ModBitset).insert j).union aj
          pure (!subsumedAll && !(allCov.inter needsCone).isEmpty)
        else if mod.isModule then
          let k := NeedsKind.ofImport imp
          let directUse := needs.has k j ||
            (imp.isExported && needs.has { k with isExported := false } j)
          let some tj := transDeps[j]?
            | throw <| IO.userError s!"missing transDeps for {imp.module}"
          let cov := addTransitiveImps {} imp j tj
          let mut other : ModNeeds := {}
          for initImp in initImports do
            let some ijIdx := env.getModuleIdx? initImp.module
              | throw <| IO.userError s!"missing Init moduleIdx while checking {pm.name}"
            let ij := ijIdx.toNat
            let some tij := transDeps[ij]?
              | throw <| IO.userError s!"missing transDeps for Init"
            other := addTransitiveImps other initImp ij tij
          for h2 : idx2 in *...uniqueExplicit.size do
            if idx2 != idx then
              let imp2 := uniqueExplicit[idx2]
              let some j2Idx := env.getModuleIdx? imp2.module
                | throw <| IO.userError s!"missing moduleIdx for {imp2.module} in {pm.name}"
              let j2 := j2Idx.toNat
              let some tj2 := transDeps[j2]?
                | throw <| IO.userError s!"missing transDeps for {imp2.module}"
              other := addTransitiveImps other imp2 j2 tj2
          pure (directUse || cov.hasExclusiveNeed other needs)
        else
          let flatNeeds := needs.allFlat
          let directUse := flatNeeds.has j
          let some fj := flatTrans[j]?
            | throw <| IO.userError s!"missing flatTrans for {imp.module}"
          let cov := (({} : ModBitset).insert j).union fj
          let mut other : ModBitset := {}
          for initImp in initImports do
            let some ijIdx := env.getModuleIdx? initImp.module
              | throw <| IO.userError s!"missing Init moduleIdx while checking {pm.name}"
            let ij := ijIdx.toNat
            let some fij := flatTrans[ij]?
              | throw <| IO.userError s!"missing flatTrans for Init"
            other := other.insert ij |>.union fij
          for h2 : idx2 in *...uniqueExplicit.size do
            if idx2 != idx then
              let imp2 := uniqueExplicit[idx2]
              let some j2Idx := env.getModuleIdx? imp2.module
                | throw <| IO.userError s!"missing moduleIdx for {imp2.module} in {pm.name}"
              let j2 := j2Idx.toNat
              let some fj2 := flatTrans[j2]?
                | throw <| IO.userError s!"missing flatTrans for {imp2.module}"
              other := other.insert j2 |>.union fj2
          pure (directUse || !((cov.inter flatNeeds).sub other).isEmpty)
      if !isUsed then
        let key := (pm.name, imp)
        if allowSet.contains key then
          usedAllow := usedAllow.insert key
        else
          findings := findings.push s!"{pm.name}: unused direct import `{formatImport srcIsModule imp}`"
  return (checked, usedAllow, findings)

def importToJson (imp : Import) : Json :=
  Json.mkObj
    [ ("module", toJson imp.module.toString)
    , ("isExported", toJson imp.isExported)
    , ("isMeta", toJson imp.isMeta)
    , ("importAll", toJson imp.importAll) ]

def importFromJson (j : Json) : Except String Import := do
  let modStr ← j.getObjValAs? String "module"
  let isExported ← j.getObjValAs? Bool "isExported"
  let isMeta ← j.getObjValAs? Bool "isMeta"
  let importAll ← j.getObjValAs? Bool "importAll"
  return { module := modStr.toName, isExported, isMeta, importAll }

def allowEntryToJson (e : Name × Import) : Json :=
  Json.mkObj
    [ ("mod", toJson e.1.toString)
    , ("imp", importToJson e.2) ]

def allowEntryFromJson (j : Json) : Except String (Name × Import) := do
  let modStr ← j.getObjValAs? String "mod"
  let impJson ← j.getObjVal? "imp"
  let imp ← importFromJson impJson
  return (modStr.toName, imp)

def checkRootImportsInProcess (projectMods : Std.HashMap Name ProjectModule)
    (allowSet : Std.HashSet (Name × Import))
    (checked : Std.HashSet Name)
    (rootMod : Name) :
    IO (Array Name × Array (Name × Import) × Array String) := do
  let imps : Array Import := #[{ module := rootMod }]
  let (_, s) ← importModulesCore imps (isExported := true) |>.run
  let s := s.markAllExported
  let env ← finalizeImport s (isModule := true) imps {} (leakEnv := true) (loadExts := false)
  let (checked', usedAllow', findings) ←
    analyzeRootEnv env projectMods allowSet checked {} #[] rootMod
  let newlyChecked := checked'.fold (init := #[]) fun acc n =>
    if checked.contains n then acc else acc.push n
  let newlyUsed := usedAllow'.fold (init := #[]) fun acc e => acc.push e
  return (newlyChecked, newlyUsed, findings)

def runImportRootWorker (rootMod : Name) (alreadyChecked : Array Name) :
    IO (Array Name × Array (Name × Import) × Array String) := do
  let exePath ← IO.appPath
  let mut args : Array String := #["--check-import-root", rootMod.toString]
  for n in alreadyChecked do
    args := args.push n.toString
  let out ← IO.Process.output { cmd := exePath.toString, args }
  unless out.exitCode == 0 do
    throw <| IO.userError s!"import check worker failed for {rootMod}:\n{out.stderr}{out.stdout}"
  let json ← match Json.parse out.stdout with
    | .ok j => pure j
    | .error err => throw <| IO.userError s!"invalid import check worker JSON for {rootMod}: {err}"
  let checkedStrs ← match json.getObjValAs? (Array String) "checked" with
    | .ok xs => pure xs
    | .error err => throw <| IO.userError s!"invalid worker checked field for {rootMod}: {err}"
  let usedJson ← match json.getObjValAs? (Array Json) "usedAllow" with
    | .ok xs => pure xs
    | .error err => throw <| IO.userError s!"invalid worker usedAllow field for {rootMod}: {err}"
  let mut usedAllow : Array (Name × Import) := #[]
  for uj in usedJson do
    match allowEntryFromJson uj with
    | .ok e => usedAllow := usedAllow.push e
    | .error err => throw <| IO.userError s!"invalid worker allowlist entry for {rootMod}: {err}"
  let findings ← match json.getObjValAs? (Array String) "findings" with
    | .ok xs => pure xs
    | .error err => throw <| IO.userError s!"invalid worker findings field for {rootMod}: {err}"
  return (checkedStrs.map String.toName, usedAllow, findings)

def checkProjectImports (cwd parentDir : System.FilePath)
    (parentPkg specPkg : Lake.Package) : IO (Nat × Nat) := do
  let mut allowSet : Std.HashSet (Name × Import) := {}
  for entry in allowedUnusedImports do
    if allowSet.contains entry then
      throw <| IO.userError s!"duplicate entry in allowedUnusedImports: ({entry.1}, {entry.2})"
    allowSet := allowSet.insert entry
  let projectMods ← discoverProjectModules cwd parentDir parentPkg specPkg
  let mut checked : Std.HashSet Name := {}
  let mut usedAllow : Std.HashSet (Name × Import) := {}
  let mut findings : Array String := #[]
  let mut exeRoots : Array Name := #[]
  for exe in parentPkg.leanExes do
    exeRoots := exeRoots.push exe.root.name
  for exe in specPkg.leanExes do
    exeRoots := exeRoots.push exe.root.name
  for root in exeRoots do
    let already := checked.fold (init := #[]) fun acc n => acc.push n
    let (newlyChecked, newlyUsed, rootFindings) ← runImportRootWorker root already
    for n in newlyChecked do
      unless projectMods.contains n do
        throw <| IO.userError s!"import check worker returned unknown module {n} for root {root}"
      checked := checked.insert n
    for e in newlyUsed do
      unless allowSet.contains e do
        throw <| IO.userError s!"import check worker returned unknown allowlist entry ({e.1}, `{e.2}`) for root {root}"
      usedAllow := usedAllow.insert e
    findings := findings ++ rootFindings
  let remaining := (projectMods.fold (init := #[]) fun acc n _ =>
    if checked.contains n then acc else acc.push n).qsort Name.lt
  for modName in remaining do
    if !checked.contains modName then
      let already := checked.fold (init := #[]) fun acc n => acc.push n
      let (newlyChecked, newlyUsed, rootFindings) ← runImportRootWorker modName already
      for n in newlyChecked do
        unless projectMods.contains n do
          throw <| IO.userError s!"import check worker returned unknown module {n} for root {modName}"
        checked := checked.insert n
      for e in newlyUsed do
        unless allowSet.contains e do
          throw <| IO.userError s!"import check worker returned unknown allowlist entry ({e.1}, `{e.2}`) for root {modName}"
        usedAllow := usedAllow.insert e
      findings := findings ++ rootFindings
  unless checked.size == projectMods.size do
    throw <| IO.userError s!"import check coverage mismatch: checked {checked.size}, discovered {projectMods.size}"
  for entry in allowedUnusedImports do
    unless usedAllow.contains entry do
      findings := findings.push s!"stale/unused entry in allowedUnusedImports: ({entry.1}, `{entry.2}`)"
  unless findings.isEmpty do
    let sorted := findings.qsort (· < ·)
    throw <| IO.userError s!"import check failed ({sorted.size} finding(s)):\n{"\n".intercalate sorted.toList}"
  return (checked.size, usedAllow.size)

def runImportWorkerMode (rootMod : Name) (alreadyChecked : List String) : IO Unit := do
  let cwd ← IO.currentDir
  let parentDir := cwd / ".."
  let (parentPkg, specPkg) ← loadPackages cwd parentDir
  initSearchPath (← findSysroot) [specPkg.leanLibDir, parentPkg.leanLibDir]
  let mut allowSet : Std.HashSet (Name × Import) := {}
  for entry in allowedUnusedImports do
    allowSet := allowSet.insert entry
  let projectMods ← discoverProjectModules cwd parentDir parentPkg specPkg
  let mut checked : Std.HashSet Name := {}
  for s in alreadyChecked do
    checked := checked.insert s.toName
  let (newlyChecked, newlyUsed, findings) ←
    checkRootImportsInProcess projectMods allowSet checked rootMod
  let payload := Json.mkObj
    [ ("checked", toJson (newlyChecked.map Name.toString))
    , ("usedAllow", Json.arr (newlyUsed.map allowEntryToJson))
    , ("findings", toJson findings) ]
  IO.println payload.compress

public unsafe def main (args : List String) : IO Unit := do
  match args with
  | "--check-import-root" :: rootStr :: rest =>
    runImportWorkerMode rootStr.toName rest
    return
  | [] => pure ()
  | _ => throw <| IO.userError s!"unexpected spec-check arguments: {args}"
  let cwd ← IO.currentDir
  let parentDir := cwd / ".."
  let (parentPkg, specPkg) ← loadPackages cwd parentDir
  initSearchPath (← findSysroot) [specPkg.leanLibDir, parentPkg.leanLibDir]
  enableInitializersExecution
  let (importChecked, importAllowlisted) ← checkProjectImports cwd parentDir parentPkg specPkg
  let built ← loadLibModules cwd `NoCommentsSpecification
  let exes := Execution.lakeExecutables parentPkg
  let mods : Array Import :=
    #[ { module := `NoComments.Core, importAll := true }
     , { module := `NoComments.Config, importAll := true }
     , { module := `NoComments.RatchetCore, importAll := true }
     , { module := `NoCommentsSpecification, importAll := true } ]
  let env ← importModules mods {} (loadExts := true)
  let ctx : Core.Context := { fileName := "<check>", fileMap := default }
  let ((implCountDecls, auditCount, axCount, confCount, implCount, reqCount, execCount), _) ←
      (Meta.MetaM.run' (do
    let impl ← implDecls (← getEnv)
    for recName in recordNames do
      Cone.requireIndependent recName impl
    let auditTargets := env.constants.fold (init := []) fun acc n ci =>
      let userName := privateToUserName n
      if userName.toString.startsWith "NoCommentsSpecification." && !userName.isInternal &&
          hasCodeAuditTarget ci then
        n :: acc
      else acc
    checkAuditTargets auditTargets
    for tgt in auditTargets do
      CodeAudit.requireCodes tgt
    let confirmed ← Confirmation.Read.check built
    unless confirmed.findings.isEmpty do
      throwError "confirmation findings: {confirmed.findings.length}"
    checkDelegationBoundary confirmed
    let implemented ← Implementation.Read.check built
    unless implemented.findings.isEmpty do
      throwError "implementation findings: {repr implemented.findings}"
    unless implemented.awaiting.isEmpty do
      throwError "deliverables still awaiting implementation: {repr implemented.awaiting}"
    unless implemented.implementations.length == recordNames.length do
      throwError "implementation count mismatch: expected {recordNames.length}, got {implemented.implementations.length}"
    let required ← Required.Read.check built
    unless required.findings.isEmpty do
      throwError "required-theorems findings:\n{"\n".intercalate (required.findings.map (·.message))}"
    unless required.deferredO2Run.isEmpty do
      throwError "deliverables still defer O2Run: {repr required.deferredO2Run}"
    unless required.casesComparisons.isEmpty do
      throwError "deliverables still use cases comparisons: {repr required.casesComparisons}"
    unless required.unprovedComparisons.isEmpty do
      throwError "deliverables have unproved comparison directions: {repr required.unprovedComparisons}"
    checkRequiredMembership built required.theorems
    let executed ← Execution.Read.checkStrict built exes
    unless executed.findings.isEmpty do
      throwError "execution findings: {repr executed.findings}"
    unless executed.notRun.isEmpty do
      throwError "deliverables not claimed by any executable: {repr executed.notRun}"
    unless executed.reached.length == recordNames.length do
      throwError "execution count mismatch: expected {recordNames.length}, got {executed.reached.length}"
    unless executed.reached.all (fun (_, exe, _) => exe == `«no-comments») do
      throwError "unexpected executable in execution report: {repr executed.reached}"
    let axCount ← checkAxioms built
    pure (impl.length, auditTargets.length, axCount, confirmed.counted.length,
      implemented.implementations.length, required.theorems.length, executed.reached.length)
    : Meta.MetaM (Nat × Nat × Nat × Nat × Nat × Nat × Nat))).toIO ctx { env := env }
  IO.println s!"check ok: records={recordNames.length} impl_excluded={implCountDecls} code_audited={auditCount} confirmed_answers={confCount} implemented={implCount} required_theorems={reqCount} executed={execCount} axiom_checked={axCount} import_checked={importChecked} import_allowlisted={importAllowlisted}"
