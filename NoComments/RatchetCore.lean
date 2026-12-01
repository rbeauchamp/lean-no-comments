module

public import Lean.Data.Json
public import Std.Data.HashMap
public import NoComments.Core
public import NoComments.Config
import Std.Data.HashMap.Lemmas

namespace NoComments.RatchetCore

open NoComments

public section

structure RatchetEntry where
  file : String
  comments : Nat
  lines : Nat
  fingerprints : Core.SortedFingerprints

structure FileAnalysis where
  file : String
  comments : Array Core.Comment
  lines : Nat
  fingerprints : Core.SortedFingerprints

def analyzeComments (file : String) (comments : Array Core.Comment) : FileAnalysis :=
  let fps := Core.sortFingerprints (comments.map (·.fingerprint))
  let lines := Core.distinctCommentLines comments
  { file, comments, lines, fingerprints := fps }

private def checkAllowedKeys (context : String) (obj : Std.TreeMap.Raw String Lean.Json compare)
    (allowed : Array String) : Except String Unit := do
  for (k, _) in obj.toList do
    unless allowed.contains k do
      throw s!"unknown key '{k}' in {context}"

private def getRequiredField (context : String) (obj : Std.TreeMap.Raw String Lean.Json compare)
    (key : String) : Except String Lean.Json :=
  match obj.get? key with
  | some v => .ok v
  | none => .error s!"missing required field '{key}' in {context}"

def parseRatchetEntry (idx : Nat) (j : Lean.Json) : Except String RatchetEntry := do
  let ctx := s!"ratchet[{idx}]"
  let obj ← j.getObj?
  checkAllowedKeys ctx obj #["file", "comments", "lines", "fingerprints"]
  let fileRaw ← (← getRequiredField ctx obj "file").getStr?
  let file ← Config.normalizeRelFile s!"{ctx}.file" fileRaw
  let comments ← (← getRequiredField ctx obj "comments").getNat?
  let lines ← (← getRequiredField ctx obj "lines").getNat?
  let fpsJson ← (← getRequiredField ctx obj "fingerprints").getArr?
  let fpsRaw ← fpsJson.mapM (·.getStr?)
  if comments == 0 then
    throw s!"{ctx} ({file}) has 0 comments; clean files must be omitted from the ratchet"
  if lines == 0 then
    throw s!"{ctx} ({file}) has comments but lines = 0"
  if fpsRaw.size != comments then
    throw s!"{ctx} ({file}) declares comments = {comments} but has {fpsRaw.size} fingerprints"
  for fp in fpsRaw do
    unless Core.isFingerprint fp do
      throw s!"{ctx} ({file}) contains invalid fingerprint '{fp}'"
  match hord : Core.firstOutOfOrder fpsRaw.toList with
  | some bad =>
    throw s!"{ctx} ({file}) fingerprints are not sorted (out of order at '{bad}')"
  | none =>
    have hsorted : fpsRaw.toList.Pairwise (· ≤ ·) :=
      (Core.firstOutOfOrder_eq_none_iff fpsRaw.toList).mp hord
    return {
      file
      comments
      lines
      fingerprints := ⟨fpsRaw, hsorted⟩
    }

def parseRatchetJson (json : Lean.Json) : Except String (Std.HashMap String RatchetEntry) := do
  let arr ← json.getArr?
  let mut map : Std.HashMap String RatchetEntry := {}
  for h : idx in [:arr.size] do
    let entry ← parseRatchetEntry idx arr[idx]
    if map.contains entry.file then
      throw s!"duplicate ratchet entry for '{entry.file}'"
    map := map.insert entry.file entry
  return map

def checkExactSync (analysis : FileAnalysis) (entry? : Option RatchetEntry) :
    Array String := Id.run do
  let mut errs : Array String := #[]
  match entry? with
  | none =>
    if !analysis.comments.isEmpty || analysis.lines != 0 then
      errs := errs.push
        s!"{analysis.file}: has {analysis.comments.size} comment(s) across {analysis.lines} line(s), but is missing from the checked-in ratchet"
  | some entry =>
    if entry.comments != analysis.comments.size then
      errs := errs.push
        s!"{analysis.file}: checked-in ratchet declares {entry.comments} comment(s), found {analysis.comments.size}"
    if entry.lines != analysis.lines then
      errs := errs.push
        s!"{analysis.file}: checked-in ratchet declares {entry.lines} line(s), found {analysis.lines}"
    let extraInLive := Core.missingFrom analysis.fingerprints entry.fingerprints
    let missingFromLive := Core.missingFrom entry.fingerprints analysis.fingerprints
    unless extraInLive.isEmpty && missingFromLive.isEmpty do
      errs := errs.push
        s!"{analysis.file}: fingerprint multiset differs from checked-in ratchet (unexpected: {extraInLive.size}, stale: {missingFromLive.size})"
  return errs

def checkMonotonicFile (file : String) (liveFps : Core.SortedFingerprints)
    (liveComments liveLines : Nat) (baseEntry? : Option RatchetEntry) : Array String := Id.run do
  let mut errs : Array String := #[]
  let (expFps, expComments, expLines) := match baseEntry? with
    | some e => (e.fingerprints, e.comments, e.lines)
    | none => (Core.SortedFingerprints.empty, 0, 0)
  let added := Core.missingFrom liveFps expFps
  unless added.isEmpty do
    errs := errs.push
      s!"{file}: added {added.size} new/modified comment(s) above merge-base ratchet ({liveComments} vs base {expComments})"
  if liveLines > expLines then
    errs := errs.push
      s!"{file}: comment line count increased from {expLines} to {liveLines}"
  return errs

def validateCheck (analyses : Array FileAnalysis) (checkedFiles excludedFiles : Array String)
    (currentRatchet : Std.HashMap String RatchetEntry)
    (baseRatchet? : Option (Std.HashMap String RatchetEntry))
    (targetFile? : Option String) : Except String Unit := do
  let mut errs : Array String := #[]
  for (f, _) in currentRatchet.toList do
    if excludedFiles.contains f then
      errs := errs.push s!"checked-in ratchet contains excluded file '{f}'"
    else unless checkedFiles.contains f do
      errs := errs.push s!"checked-in ratchet contains unknown or untracked file '{f}'"
  if let some baseRatchet := baseRatchet? then
    for (f, _) in baseRatchet.toList do
      if excludedFiles.contains f then
        errs := errs.push s!"cannot exclude '{f}' because merge-base ratchet still tracks comments in it"
  match targetFile? with
  | some target =>
    let some live := analyses.find? (·.file == target)
      | throw s!"missing analysis for target file '{target}'"
    errs := errs ++ checkExactSync live currentRatchet[target]?
    if let some baseRatchet := baseRatchet? then
      errs := errs ++ checkMonotonicFile target live.fingerprints live.comments.size live.lines
        baseRatchet[target]?
  | none =>
    let mut liveMap : Std.HashMap String FileAnalysis := {}
    for a in analyses do
      liveMap := liveMap.insert a.file a
      errs := errs ++ checkExactSync a currentRatchet[a.file]?
      if let some baseRatchet := baseRatchet? then
        errs := errs ++ checkMonotonicFile a.file a.fingerprints a.comments.size a.lines
          baseRatchet[a.file]?
    if let some baseRatchet := baseRatchet? then
      for (f, _) in baseRatchet.toList do
        unless liveMap.contains f do
          errs := errs ++ checkMonotonicFile f Core.SortedFingerprints.empty 0 0 baseRatchet[f]?
  unless errs.isEmpty do
    throw (String.intercalate "\n" errs.toList)

@[expose] def maxShardCount : Nat := 1024

structure ShardSpec where
  index : Nat
  count : Nat
  hIndexLt : index < count

@[expose] def isAsciiDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

@[expose] def isAsciiNonZeroDigit (c : Char) : Bool :=
  '1' ≤ c && c ≤ '9'

@[expose] def evalDecimalChars (acc : Nat) : List Char → Nat :=
  List.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) acc

@[expose] def parseStrictDecimalChars (acc : Nat) : List Char → Option Nat
  | [] => some acc
  | c :: rest =>
    if isAsciiDigit c then
      parseStrictDecimalChars (acc * 10 + (c.toNat - '0'.toNat)) rest
    else
      none

@[expose] def parseStrictDecimalList : List Char → Option Nat
  | [] => none
  | [c] =>
    if c == '0' then some 0
    else if isAsciiNonZeroDigit c then some (c.toNat - '0'.toNat)
    else none
  | c :: rest =>
    if isAsciiNonZeroDigit c then
      parseStrictDecimalChars (c.toNat - '0'.toNat) rest
    else
      none

@[expose] def IsStrictDecimalChars (cs : List Char) (n : Nat) : Prop :=
  (cs = ['0'] ∧ n = 0) ∨
  (∃ c rest, cs = c :: rest ∧ '1' ≤ c ∧ c ≤ '9' ∧
    (∀ d ∈ rest, '0' ≤ d ∧ d ≤ '9') ∧
    evalDecimalChars 0 cs = n)

@[expose] def splitSingleSlashAux (acc : List Char) :
    List Char → Option (List Char × List Char)
  | [] => none
  | c :: rest =>
    if c == '/' then
      if rest.contains '/' then none
      else some (acc.reverse, rest)
    else
      splitSingleSlashAux (c :: acc) rest

@[expose] def splitSingleSlash (raw : String) : Option (List Char × List Char) :=
  splitSingleSlashAux [] raw.toList

@[expose] def parseShardSpec (raw : String) : Except String ShardSpec :=
  match splitSingleSlash raw with
  | none =>
    .error s!"invalid --shard '{raw}': expected '<s/K>' with a single '/'"
  | some (sChars, kChars) =>
    match parseStrictDecimalList sChars, parseStrictDecimalList kChars with
    | some s, some k =>
      if _hk : 1 ≤ k ∧ k ≤ maxShardCount then
        if hlt : s < k then
          .ok ⟨s, k, hlt⟩
        else
          .error s!"invalid --shard '{raw}': shard index {s} must satisfy 0 <= s < {k}"
      else
        .error s!"invalid --shard '{raw}': shard count {k} must satisfy 1 <= K <= {maxShardCount}"
    | _, _ =>
      .error s!"invalid --shard '{raw}': expected strict decimal '<s/K>' without leading zeros or whitespace"

@[expose] def shardSelects (shardIdx shardCount idx : Nat) : Bool :=
  shardCount > 0 && idx % shardCount == shardIdx

@[expose] def shardIndices (shardIdx shardCount total : Nat) : List Nat :=
  (List.range total).filter (shardSelects shardIdx shardCount)

@[expose] def sortCheckedFiles (checkedFiles : Array String) : Array String :=
  (checkedFiles.toList.mergeSort (fun a b => decide (a ≤ b))).toArray

@[expose] def firstDuplicateSorted : List String → Option String
  | [] | [_] => none
  | a :: b :: rest => if a == b then some a else firstDuplicateSorted (b :: rest)

@[expose] def selectShardList (shardIdx shardCount idx : Nat) : List String → List String
  | [] => []
  | f :: rest =>
    if shardSelects shardIdx shardCount idx then
      f :: selectShardList shardIdx shardCount (idx + 1) rest
    else
      selectShardList shardIdx shardCount (idx + 1) rest

@[expose] def selectShardFiles (shard : ShardSpec) (checkedFiles : Array String) : Array String :=
  (selectShardList shard.index shard.count 0 (sortCheckedFiles checkedFiles).toList).toArray

private def mkStringSet (xs : Array String) : Std.HashMap String Unit :=
  xs.foldl (fun m s => m.insert s ()) {}

def validateShardCheck (analyses : Array FileAnalysis)
    (checkedFiles excludedFiles : Array String)
    (currentRatchet : Std.HashMap String RatchetEntry)
    (baseRatchet? : Option (Std.HashMap String RatchetEntry))
    (shard : ShardSpec) : Except String Unit :=
  let sortedChecked := sortCheckedFiles checkedFiles
  let dupErrs : Array String :=
    match firstDuplicateSorted sortedChecked.toList with
    | some dup => #[s!"duplicate checked file '{dup}'"]
    | none => #[]
  let checkedSet := mkStringSet checkedFiles
  let excludedSet := mkStringSet excludedFiles
  let curMembershipErrs : Array String :=
    currentRatchet.toList.foldl (init := #[]) fun acc (f, _) =>
      if excludedSet.contains f then
        acc.push s!"checked-in ratchet contains excluded file '{f}'"
      else if !checkedSet.contains f then
        acc.push s!"checked-in ratchet contains unknown or untracked file '{f}'"
      else
        acc
  let shardFiles := (selectShardList shard.index shard.count 0 sortedChecked.toList).toArray
  let shardSet := mkStringSet shardFiles
  let baseGlobalErrs : Array String :=
    match baseRatchet? with
    | none => #[]
    | some baseRatchet =>
      let baseExclErrs := baseRatchet.toList.foldl (init := #[]) fun acc (f, _) =>
        if excludedSet.contains f then
          acc.push s!"cannot exclude '{f}' because merge-base ratchet still tracks comments in it"
        else
          acc
      let curMonoErrs := currentRatchet.toList.foldl (init := #[]) fun acc (f, curEntry) =>
        if !shardSet.contains f then
          acc ++ checkMonotonicFile f curEntry.fingerprints curEntry.comments curEntry.lines baseRatchet[f]?
        else
          acc
      baseExclErrs ++ curMonoErrs
  let (analysisErrs, seenSet) :=
    analyses.foldl (init := (#[], ({} : Std.HashMap String Unit))) fun (acc, seen) a =>
      let acc1 :=
        if !shardSet.contains a.file then
          acc.push s!"unexpected analysis for '{a.file}' outside shard {shard.index}/{shard.count}"
        else
          acc
      let acc2 :=
        if seen.contains a.file then
          acc1.push s!"duplicate analysis for '{a.file}'"
        else
          acc1
      let acc3 := acc2 ++ checkExactSync a currentRatchet[a.file]?
      let acc4 := match baseRatchet? with
        | some baseRatchet =>
          acc3 ++ checkMonotonicFile a.file a.fingerprints a.comments.size a.lines baseRatchet[a.file]?
        | none => acc3
      (acc4, seen.insert a.file ())
  let missingErrs : Array String :=
    shardFiles.foldl (init := #[]) fun acc f =>
      if !seenSet.contains f then
        acc.push s!"missing analysis for shard {shard.index}/{shard.count} file '{f}'"
      else
        acc
  let errs := dupErrs ++ curMembershipErrs ++ baseGlobalErrs ++ analysisErrs ++ missingErrs
  if errs.isEmpty then
    .ok ()
  else
    .error (String.intercalate "\n" errs.toList)

private theorem isAsciiDigit_iff (c : Char) :
    isAsciiDigit c = true ↔ '0' ≤ c ∧ c ≤ '9' := by
  simp [isAsciiDigit]

private theorem isAsciiNonZeroDigit_iff (c : Char) :
    isAsciiNonZeroDigit c = true ↔ '1' ≤ c ∧ c ≤ '9' := by
  simp [isAsciiNonZeroDigit]

theorem parseStrictDecimalChars_eq_some_iff (acc : Nat) (cs : List Char) (n : Nat) :
    parseStrictDecimalChars acc cs = some n ↔
      (∀ d ∈ cs, '0' ≤ d ∧ d ≤ '9') ∧ evalDecimalChars acc cs = n := by
  induction cs generalizing acc with
  | nil =>
    simp [parseStrictDecimalChars, evalDecimalChars]
  | cons c rest ih =>
    simp only [parseStrictDecimalChars, evalDecimalChars, List.foldl_cons, List.mem_cons,
      forall_eq_or_imp]
    cases hd : isAsciiDigit c with
    | true =>
      have hc : '0' ≤ c ∧ c ≤ '9' := (isAsciiDigit_iff c).mp hd
      simp only [↓reduceIte, ih, evalDecimalChars, hc, true_and]
    | false =>
      have hnc : ¬ ('0' ≤ c ∧ c ≤ '9') := fun h => by
        rw [(isAsciiDigit_iff c).mpr h] at hd
        cases hd
      simp [hnc]

theorem parseStrictDecimalList_eq_some_iff (cs : List Char) (n : Nat) :
    parseStrictDecimalList cs = some n ↔ IsStrictDecimalChars cs n := by
  cases cs with
  | nil =>
    simp [parseStrictDecimalList, IsStrictDecimalChars]
  | cons c rest =>
    cases rest with
    | nil =>
      by_cases h0 : c = '0'
      · subst h0
        simp only [parseStrictDecimalList, beq_self_eq_true, ↓reduceIte, Option.some.injEq,
          IsStrictDecimalChars, List.cons.injEq, true_and]
        constructor
        · intro hn
          exact Or.inl hn.symm
        · rintro (rfl | ⟨c', rest', heq, h1, _⟩)
          · rfl
          · cases heq.1
            exact absurd h1 (by decide)
      · have h0b : (c == '0') = false := beq_false_of_ne h0
        simp only [parseStrictDecimalList, h0b, Bool.false_eq_true, ↓reduceIte]
        cases hnz : isAsciiNonZeroDigit c with
        | true =>
          have hc : '1' ≤ c ∧ c ≤ '9' := (isAsciiNonZeroDigit_iff c).mp hnz
          simp only [↓reduceIte, Option.some.injEq, IsStrictDecimalChars,
            List.cons.injEq, and_true, h0, false_and, false_or]
          constructor
          · intro h
            exact ⟨c, [], ⟨rfl, rfl⟩, hc.1, hc.2, (fun _ hm => nomatch hm), by
              simpa [evalDecimalChars] using h⟩
          · rintro ⟨c', rest', ⟨rfl, rfl⟩, _, _, _, heval⟩
            simpa [evalDecimalChars] using heval
        | false =>
          have hnc : ¬ ('1' ≤ c ∧ c ≤ '9') := fun h => by
            rw [(isAsciiNonZeroDigit_iff c).mpr h] at hnz
            cases hnz
          simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff,
            IsStrictDecimalChars, List.cons.injEq, and_true, h0, false_and, false_or]
          rintro ⟨c', rest', ⟨rfl, _⟩, h1, h9, _⟩
          exact hnc ⟨h1, h9⟩
    | cons c2 tail =>
      simp only [parseStrictDecimalList]
      cases hnz : isAsciiNonZeroDigit c with
      | true =>
        have hc : '1' ≤ c ∧ c ≤ '9' := (isAsciiNonZeroDigit_iff c).mp hnz
        simp only [↓reduceIte, parseStrictDecimalChars_eq_some_iff, IsStrictDecimalChars,
          List.cons.injEq, reduceCtorEq, and_false, false_and, false_or]
        constructor
        · rintro ⟨hdigits, heval⟩
          refine ⟨c, c2 :: tail, ⟨rfl, rfl⟩, hc.1, hc.2, hdigits, ?_⟩
          simpa [evalDecimalChars] using heval
        · rintro ⟨c', rest', ⟨rfl, rfl⟩, _, _, hdigits, heval⟩
          exact ⟨hdigits, by simpa [evalDecimalChars] using heval⟩
      | false =>
        have hnc : ¬ ('1' ≤ c ∧ c ≤ '9') := fun h => by
          rw [(isAsciiNonZeroDigit_iff c).mpr h] at hnz
          cases hnz
        simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff,
          IsStrictDecimalChars, List.cons.injEq, reduceCtorEq, and_false, false_and, false_or]
        rintro ⟨c', rest', ⟨rfl, _⟩, h1, h9, _⟩
        exact hnc ⟨h1, h9⟩

private theorem splitSingleSlashAux_eq_some_iff (acc cs lhs rhs : List Char) :
    splitSingleSlashAux acc cs = some (lhs, rhs) ↔
      ∃ pre, cs = pre ++ '/' :: rhs ∧ lhs = acc.reverse ++ pre ∧ '/' ∉ pre ∧ '/' ∉ rhs := by
  induction cs generalizing acc with
  | nil =>
    simp only [splitSingleSlashAux, reduceCtorEq, false_iff]
    rintro ⟨pre, hpre, _⟩
    cases pre <;> cases hpre
  | cons c rest ih =>
    by_cases hc : c = '/'
    · subst hc
      simp only [splitSingleSlashAux, beq_self_eq_true, ↓reduceIte]
      cases hmem : rest.contains '/' with
      | true =>
        have hslash : '/' ∈ rest := List.contains_iff_mem.mp hmem
        simp only [↓reduceIte, reduceCtorEq, false_iff]
        rintro ⟨pre, hpre, _, hnoPre, hnoRhs⟩
        cases pre with
        | nil =>
          injection hpre with _ hrest
          subst hrest
          exact hnoRhs hslash
        | cons p ps =>
          injection hpre with hp _
          subst hp
          exact hnoPre List.mem_cons_self
      | false =>
        have hnoSlash : '/' ∉ rest := fun h => by
          rw [List.contains_iff_mem.mpr h] at hmem
          cases hmem
        simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl⟩
          refine ⟨[], rfl, by simp, (fun h => nomatch h), hnoSlash⟩
        · rintro ⟨pre, hpre, hlhs, hnoPre, _⟩
          cases pre with
          | nil =>
            injection hpre with _ hrest
            exact ⟨by simpa using hlhs.symm, hrest⟩
          | cons p ps =>
            injection hpre with hp _
            subst hp
            exact False.elim (hnoPre List.mem_cons_self)
    · have hcb : (c == '/') = false := beq_false_of_ne hc
      simp only [splitSingleSlashAux, hcb, Bool.false_eq_true, ↓reduceIte]
      rw [ih (c :: acc)]
      constructor
      · rintro ⟨pre, hrest, hlhs, hnoPre, hnoRhs⟩
        refine ⟨c :: pre, by simp [hrest], by simpa [List.reverse_cons, List.append_assoc] using hlhs,
          ?_, hnoRhs⟩
        intro h
        rcases List.mem_cons.mp h with hEq | hMem
        · exact hc hEq.symm
        · exact hnoPre hMem
      · rintro ⟨pre, hpre, hlhs, hnoPre, hnoRhs⟩
        cases pre with
        | nil =>
          injection hpre with hEq _
          exact False.elim (hc hEq)
        | cons p ps =>
          injection hpre with hp hrest
          subst hp
          refine ⟨ps, hrest, by simpa [List.reverse_cons, List.append_assoc] using hlhs,
            fun h => hnoPre (List.mem_cons_of_mem _ h), hnoRhs⟩

theorem splitSingleSlash_eq_some_iff (raw : String) (lhs rhs : List Char) :
    splitSingleSlash raw = some (lhs, rhs) ↔
      raw.toList = lhs ++ '/' :: rhs ∧ '/' ∉ lhs ∧ '/' ∉ rhs := by
  unfold splitSingleSlash
  rw [splitSingleSlashAux_eq_some_iff]
  constructor
  · rintro ⟨pre, hraw, rfl, hnoPre, hnoRhs⟩
    exact ⟨by simpa using hraw, by simpa using hnoPre, hnoRhs⟩
  · rintro ⟨hraw, hnoLhs, hnoRhs⟩
    exact ⟨lhs, hraw, by simp, hnoLhs, hnoRhs⟩

private theorem not_slash_mem_of_isStrictDecimal {cs : List Char} {n : Nat}
    (h : IsStrictDecimalChars cs n) : '/' ∉ cs := by
  intro hmem
  rcases h with ⟨rfl, _⟩ | ⟨c, rest, rfl, h1, _, hrest, _⟩
  · simp at hmem
  · rcases List.mem_cons.mp hmem with rfl | hrestMem
    · exact absurd h1 (by decide)
    · exact absurd (hrest '/' hrestMem).1 (by decide)

theorem parseShardSpec_ok_iff (raw : String) (spec : ShardSpec) :
    parseShardSpec raw = .ok spec ↔
      ∃ lhs rhs,
        raw.toList = lhs ++ '/' :: rhs ∧
        IsStrictDecimalChars lhs spec.index ∧
        IsStrictDecimalChars rhs spec.count ∧
        1 ≤ spec.count ∧ spec.count ≤ maxShardCount ∧
        spec.index < spec.count := by
  cases spec with
  | mk s k hlt =>
    unfold parseShardSpec
    constructor
    · intro hok
      cases hsplit : splitSingleSlash raw with
      | none =>
        rw [hsplit] at hok
        cases hok
      | some p =>
        rcases p with ⟨lhs, rhs⟩
        rw [hsplit] at hok
        dsimp only at hok
        have ⟨hraw, _, _⟩ := (splitSingleSlash_eq_some_iff raw lhs rhs).mp hsplit
        cases hs : parseStrictDecimalList lhs with
        | none =>
          rw [hs] at hok
          cases hok
        | some s' =>
          cases hk : parseStrictDecimalList rhs with
          | none =>
            rw [hs, hk] at hok
            cases hok
          | some k' =>
            rw [hs, hk] at hok
            dsimp only at hok
            split at hok
            · rename_i hkb
              split at hok
              · rename_i hlt'
                cases hok
                exact ⟨lhs, rhs, hraw,
                  (parseStrictDecimalList_eq_some_iff lhs s).mp hs,
                  (parseStrictDecimalList_eq_some_iff rhs k).mp hk,
                  hkb.1, hkb.2, hlt'⟩
              · cases hok
            · cases hok
    · rintro ⟨lhs, rhs, hraw, hs, hk, hge1, hleMax, _⟩
      have hsplit : splitSingleSlash raw = some (lhs, rhs) :=
        (splitSingleSlash_eq_some_iff raw lhs rhs).mpr
          ⟨hraw, not_slash_mem_of_isStrictDecimal hs, not_slash_mem_of_isStrictDecimal hk⟩
      have hps : parseStrictDecimalList lhs = some s :=
        (parseStrictDecimalList_eq_some_iff lhs s).mpr hs
      have hpk : parseStrictDecimalList rhs = some k :=
        (parseStrictDecimalList_eq_some_iff rhs k).mpr hk
      have hkb : 1 ≤ k ∧ k ≤ maxShardCount := ⟨hge1, hleMax⟩
      rw [hsplit]
      dsimp only
      rw [hps, hpk]
      dsimp only
      split
      · rfl
      · contradiction

theorem shardSelects_iff (s K i : Nat) :
    shardSelects s K i = true ↔ K > 0 ∧ i % K = s := by
  simp [shardSelects]

theorem shardSelects_existsUnique (n K : Nat) (hK : K > 0) (i : Nat) (_hi : i < n) :
    ∃ s, s < K ∧ shardSelects s K i = true ∧
      ∀ s', s' < K ∧ shardSelects s' K i = true → s' = s := by
  refine ⟨i % K, Nat.mod_lt i hK, (shardSelects_iff (i % K) K i).mpr ⟨hK, rfl⟩, ?_⟩
  rintro s' ⟨_, hs'⟩
  exact ((shardSelects_iff s' K i).mp hs').2.symm

theorem mem_shardIndices_iff (s K n i : Nat) :
    i ∈ shardIndices s K n ↔ i < n ∧ shardSelects s K i = true := by
  simp [shardIndices]

theorem shardIndices_disjoint (s₁ s₂ K n : Nat) (hne : s₁ ≠ s₂) (i : Nat)
    (h1 : i ∈ shardIndices s₁ K n) : i ∉ shardIndices s₂ K n := by
  intro h2
  have hm1 := (shardSelects_iff s₁ K i).mp ((mem_shardIndices_iff s₁ K n i).mp h1).2
  have hm2 := (shardSelects_iff s₂ K i).mp ((mem_shardIndices_iff s₂ K n i).mp h2).2
  exact hne (hm1.2.symm.trans hm2.2)

theorem shardIndices_union (K n : Nat) (hK : K > 0) (i : Nat) :
    i ∈ List.range n ↔ ∃ s, s < K ∧ i ∈ shardIndices s K n := by
  rw [List.mem_range]
  constructor
  · intro hi
    refine ⟨i % K, Nat.mod_lt i hK, ?_⟩
    exact (mem_shardIndices_iff (i % K) K n i).mpr ⟨hi, (shardSelects_iff (i % K) K i).mpr ⟨hK, rfl⟩⟩
  · rintro ⟨s, _, hs⟩
    exact ((mem_shardIndices_iff s K n i).mp hs).1

theorem sortCheckedFiles_perm (checkedFiles : Array String) :
    (sortCheckedFiles checkedFiles).toList.Perm checkedFiles.toList :=
  List.mergeSort_perm checkedFiles.toList (fun a b => decide (a ≤ b))

theorem sortCheckedFiles_sorted (checkedFiles : Array String) :
    (sortCheckedFiles checkedFiles).toList.Pairwise (· ≤ ·) := by
  simpa only [sortCheckedFiles, decide_eq_true_eq] using
    List.pairwise_mergeSort
      (le := fun a b : String => decide (a ≤ b))
      (fun _ _ _ h1 h2 => decide_eq_true (Std.le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
      (fun a b => by
        by_cases h : a < b
        · simp [(Std.lt_iff_le_and_ne.mp h).1]
        · simp [Std.not_lt.mp h])
      checkedFiles.toList

private theorem list_eq_of_perm_pairwise_le :
    ∀ {l₁ l₂ : List String}, l₁.Perm l₂ → l₁.Pairwise (· ≤ ·) → l₂.Pairwise (· ≤ ·) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, hperm, _, _ => by
    have := hperm.length_eq
    simp at this
  | _ :: _, [], hperm, _, _ => by
    have := hperm.length_eq
    simp at this
  | a :: as, b :: bs, hperm, hpw1, hpw2 => by
    have ⟨ha, has⟩ := List.pairwise_cons.mp hpw1
    have ⟨hb, hbs⟩ := List.pairwise_cons.mp hpw2
    have hab : a ≤ b := by
      have hbMem : b ∈ a :: as := hperm.mem_iff.mpr List.mem_cons_self
      rcases List.mem_cons.mp hbMem with rfl | hbTail
      · exact Std.le_refl _
      · exact ha b hbTail
    have hba : b ≤ a := by
      have haMem : a ∈ b :: bs := hperm.mem_iff.mp List.mem_cons_self
      rcases List.mem_cons.mp haMem with rfl | haTail
      · exact Std.le_refl _
      · exact hb a haTail
    have heq : a = b := Std.le_antisymm hab hba
    subst heq
    have htailPerm : as.Perm bs := hperm.cons_inv
    exact congrArg (a :: ·) (list_eq_of_perm_pairwise_le htailPerm has hbs)

theorem sortCheckedFiles_eq_of_perm {a b : Array String} (h : a.toList.Perm b.toList) :
    sortCheckedFiles a = sortCheckedFiles b := by
  apply Array.ext'
  exact list_eq_of_perm_pairwise_le
    ((sortCheckedFiles_perm a).trans (h.trans (sortCheckedFiles_perm b).symm))
    (sortCheckedFiles_sorted a)
    (sortCheckedFiles_sorted b)

theorem firstDuplicateSorted_eq_none_iff :
    ∀ {l : List String}, l.Pairwise (· ≤ ·) → (firstDuplicateSorted l = none ↔ l.Nodup)
  | [], _ => by simp [firstDuplicateSorted]
  | [_], _ => by simp [firstDuplicateSorted]
  | a :: b :: rest, hpw => by
    have ⟨ha, htail⟩ := List.pairwise_cons.mp hpw
    have ⟨hb, _⟩ := List.pairwise_cons.mp htail
    have hab : a ≤ b := ha b List.mem_cons_self
    unfold firstDuplicateSorted
    by_cases hEq : a = b
    · subst hEq
      simp only [beq_self_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
      intro hnd
      exact (List.nodup_cons.mp hnd).1 List.mem_cons_self
    · have hbeq : (a == b) = false := beq_false_of_ne hEq
      have halt : a < b := Std.lt_iff_le_and_ne.mpr ⟨hab, hEq⟩
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, firstDuplicateSorted_eq_none_iff htail]
      constructor
      · intro hndTail
        refine List.nodup_cons.mpr ⟨?_, hndTail⟩
        intro haMem
        rcases List.mem_cons.mp haMem with hEq2 | haRest
        · exact hEq hEq2
        · have hba : b ≤ a := hb a haRest
          exact Std.lt_irrefl (Std.lt_of_lt_of_le halt hba)
      · intro hnd
        exact (List.nodup_cons.mp hnd).2

theorem mem_selectShardList_iff (s K start : Nat) (xs : List String) (f : String) :
    f ∈ selectShardList s K start xs ↔
      ∃ (i : Nat) (hi : i < xs.length), xs[i] = f ∧ shardSelects s K (start + i) = true := by
  induction xs generalizing start with
  | nil =>
    simp [selectShardList]
  | cons x rest ih =>
    unfold selectShardList
    cases hsel : shardSelects s K start with
    | true =>
      simp only [↓reduceIte, List.mem_cons, ih (start + 1)]
      constructor
      · rintro (rfl | ⟨i, hi, hget, hsi⟩)
        · exact ⟨0, Nat.succ_pos _, rfl, by simpa using hsel⟩
        · exact ⟨i + 1, Nat.succ_lt_succ hi, hget, by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hsi⟩
      · rintro ⟨i, hi, hget, hsi⟩
        cases i with
        | zero =>
          exact Or.inl hget.symm
        | succ j =>
          exact Or.inr ⟨j, Nat.lt_of_succ_lt_succ hi, hget, by
            simpa [Nat.add_assoc, Nat.add_comm 1 j] using hsi⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ih (start + 1)]
      constructor
      · rintro ⟨i, hi, hget, hsi⟩
        exact ⟨i + 1, Nat.succ_lt_succ hi, hget, by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hsi⟩
      · rintro ⟨i, hi, hget, hsi⟩
        cases i with
        | zero =>
          simp only [Nat.add_zero] at hsi
          rw [hsel] at hsi
          cases hsi
        | succ j =>
          exact ⟨j, Nat.lt_of_succ_lt_succ hi, hget, by
            simpa [Nat.add_assoc, Nat.add_comm 1 j] using hsi⟩

theorem selectShardList_sublist (s K start : Nat) (xs : List String) :
    (selectShardList s K start xs).Sublist xs := by
  induction xs generalizing start with
  | nil =>
    simp [selectShardList]
  | cons x rest ih =>
    unfold selectShardList
    split
    · exact List.Sublist.cons_cons x (ih (start + 1))
    · exact List.Sublist.cons x (ih (start + 1))

theorem selectShardList_nodup (s K start : Nat) {xs : List String} (h : xs.Nodup) :
    (selectShardList s K start xs).Nodup :=
  h.sublist (selectShardList_sublist s K start xs)

private theorem sum_map_add (l : List Nat) (f g : Nat → Nat) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem sum_indicator_range (K m : Nat) (hK : K > 0) :
    ((List.range K).map fun s => if shardSelects s K m then 1 else 0).sum = 1 := by
  have hmem : m % K ∈ List.range K := List.mem_range.mpr (Nat.mod_lt m hK)
  have hnodup : (List.range K).Nodup := List.nodup_range
  rcases List.append_of_mem hmem with ⟨l1, l2, hsplit⟩
  have h1 : m % K ∉ l1 := by
    rw [hsplit] at hnodup
    intro hm
    have hdisj := (List.nodup_append.mp hnodup).2.2 (m % K) hm (m % K) List.mem_cons_self
    exact hdisj rfl
  have h2 : m % K ∉ l2 := by
    rw [hsplit] at hnodup
    exact (List.nodup_cons.mp (List.nodup_append.mp hnodup).2.1).1
  have hzero : ∀ l : List Nat, m % K ∉ l →
      (l.map fun s => if shardSelects s K m then 1 else 0).sum = 0 := by
    intro l hl
    induction l with
    | nil => simp
    | cons a as ih =>
      have hne : m % K ≠ a := fun h => hl (h ▸ List.mem_cons_self)
      have hfalse : shardSelects a K m = false := by
        cases hc : shardSelects a K m with
        | false => rfl
        | true =>
          exact False.elim (hne ((shardSelects_iff a K m).mp hc).2)
      simp [hfalse, ih (fun h => hl (List.mem_cons_of_mem a h))]
  rw [hsplit, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  have hself : shardSelects (m % K) K m = true :=
    (shardSelects_iff (m % K) K m).mpr ⟨hK, rfl⟩
  rw [hzero l1 h1, hzero l2 h2, hself]
  simp

theorem selectShardList_sum_lengths (K start : Nat) (hK : K > 0) (xs : List String) :
    ((List.range K).map fun s => (selectShardList s K start xs).length).sum = xs.length := by
  induction xs generalizing start with
  | nil =>
    have hzero : ∀ l : List Nat, (l.map fun s => (selectShardList s K start []).length).sum = 0 := by
      intro l
      induction l with
      | nil => simp
      | cons _ rest ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        rfl
    exact hzero (List.range K)
  | cons x rest ih =>
    have hstep :
        (fun s => (selectShardList s K start (x :: rest)).length) =
        (fun s => (if shardSelects s K start then 1 else 0) +
          (selectShardList s K (start + 1) rest).length) := by
      funext s
      rw [selectShardList]
      cases shardSelects s K start <;> simp [Nat.add_comm]
    rw [hstep, sum_map_add, sum_indicator_range K start hK, ih (start + 1)]
    simp [Nat.add_comm]

theorem mem_selectShardFiles_iff (shard : ShardSpec) (checkedFiles : Array String) (f : String) :
    f ∈ (selectShardFiles shard checkedFiles).toList ↔
      ∃ (i : Nat) (hi : i < (sortCheckedFiles checkedFiles).size),
        (sortCheckedFiles checkedFiles)[i] = f ∧
        shardSelects shard.index shard.count i = true := by
  simpa [selectShardFiles] using
    mem_selectShardList_iff shard.index shard.count 0 (sortCheckedFiles checkedFiles).toList f

theorem selectShardFiles_eq_of_perm (shard : ShardSpec) {a b : Array String}
    (h : a.toList.Perm b.toList) :
    selectShardFiles shard a = selectShardFiles shard b := by
  unfold selectShardFiles
  rw [sortCheckedFiles_eq_of_perm h]

theorem selectShardFiles_cover (K : Nat) (hK : K > 0) (checkedFiles : Array String)
    (f : String) (hf : f ∈ checkedFiles.toList) :
    ∃ (s : Nat) (hs : s < K), f ∈ (selectShardFiles ⟨s, K, hs⟩ checkedFiles).toList := by
  have hmemSorted : f ∈ (sortCheckedFiles checkedFiles).toList :=
    (sortCheckedFiles_perm checkedFiles).mem_iff.mpr hf
  rcases List.getElem_of_mem hmemSorted with ⟨i, hi, hget⟩
  refine ⟨i % K, Nat.mod_lt i hK, ?_⟩
  exact (mem_selectShardFiles_iff ⟨i % K, K, Nat.mod_lt i hK⟩ checkedFiles f).mpr
    ⟨i, by simpa using hi, by simpa using hget, (shardSelects_iff (i % K) K i).mpr ⟨hK, rfl⟩⟩

private theorem list_nodup_getElem_inj {α : Type} :
    ∀ {l : List α}, l.Nodup → ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length),
      l[i] = l[j] → i = j
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: rest, hnd, 0, 0, _, _, _ => rfl
  | a :: rest, hnd, 0, j + 1, _, hj, heq => by
    have ⟨hnot, _⟩ := List.nodup_cons.mp hnd
    have hmem : a ∈ rest := by
      rw [show a = rest[j]'(Nat.lt_of_succ_lt_succ hj) from heq]
      exact List.getElem_mem _
    exact absurd hmem hnot
  | a :: rest, hnd, i + 1, 0, hi, _, heq => by
    have ⟨hnot, _⟩ := List.nodup_cons.mp hnd
    have hmem : a ∈ rest := by
      rw [show a = rest[i]'(Nat.lt_of_succ_lt_succ hi) from heq.symm]
      exact List.getElem_mem _
    exact absurd hmem hnot
  | _ :: rest, hnd, i + 1, j + 1, hi, hj, heq => by
    have ⟨_, hndRest⟩ := List.nodup_cons.mp hnd
    exact congrArg Nat.succ (list_nodup_getElem_inj hndRest
      (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

theorem selectShardFiles_disjoint (K : Nat) (checkedFiles : Array String)
    (hnodup : checkedFiles.toList.Nodup) (s₁ s₂ : Nat) (h₁ : s₁ < K) (h₂ : s₂ < K) (f : String)
    (hf₁ : f ∈ (selectShardFiles ⟨s₁, K, h₁⟩ checkedFiles).toList)
    (hf₂ : f ∈ (selectShardFiles ⟨s₂, K, h₂⟩ checkedFiles).toList) :
    s₁ = s₂ := by
  rcases (mem_selectShardFiles_iff ⟨s₁, K, h₁⟩ checkedFiles f).mp hf₁ with ⟨i₁, hi₁, hget₁, hsel₁⟩
  rcases (mem_selectShardFiles_iff ⟨s₂, K, h₂⟩ checkedFiles f).mp hf₂ with ⟨i₂, hi₂, hget₂, hsel₂⟩
  have hndSorted : (sortCheckedFiles checkedFiles).toList.Nodup :=
    (sortCheckedFiles_perm checkedFiles).nodup_iff.mpr hnodup
  have hiEq : i₁ = i₂ := by
    have h1' : i₁ < (sortCheckedFiles checkedFiles).toList.length := by simpa using hi₁
    have h2' : i₂ < (sortCheckedFiles checkedFiles).toList.length := by simpa using hi₂
    have heq : (sortCheckedFiles checkedFiles).toList[i₁]'h1' =
        (sortCheckedFiles checkedFiles).toList[i₂]'h2' := by
      simpa using hget₁.trans hget₂.symm
    exact list_nodup_getElem_inj hndSorted h1' h2' heq
  subst hiEq
  have hm1 := ((shardSelects_iff s₁ K i₁).mp hsel₁).2
  have hm2 := ((shardSelects_iff s₂ K i₁).mp hsel₂).2
  exact hm1.symm.trans hm2

theorem selectShardFiles_nodup (shard : ShardSpec) (checkedFiles : Array String)
    (hnodup : checkedFiles.toList.Nodup) :
    (selectShardFiles shard checkedFiles).toList.Nodup :=
  selectShardList_nodup shard.index shard.count 0
    ((sortCheckedFiles_perm checkedFiles).nodup_iff.mpr hnodup)

theorem selectShardFiles_sum_sizes (K : Nat) (hK : K > 0) (checkedFiles : Array String) :
    ((List.range K).map fun s => (selectShardList s K 0 (sortCheckedFiles checkedFiles).toList).length).sum =
      checkedFiles.size := by
  rw [selectShardList_sum_lengths K 0 hK]
  simpa using (sortCheckedFiles_perm checkedFiles).length_eq

private theorem array_append_isEmpty (a b : Array String) :
    (a ++ b).isEmpty = (a.isEmpty && b.isEmpty) := by
  cases a with
  | mk l1 =>
    cases b with
    | mk l2 =>
      cases l1 <;> cases l2 <;> simp [Array.isEmpty]

private theorem array_push_isEmpty_false (a : Array String) (x : String) :
    (a.push x).isEmpty = false := by
  simp [Array.isEmpty]

private theorem array_isEmpty_iff_eq_empty (a : Array String) :
    a.isEmpty = true ↔ a = #[] := by
  cases a with
  | mk l =>
    cases l <;> simp [Array.isEmpty]

private theorem foldl_insert_unit_contains_iff (l : List String) (init : Std.HashMap String Unit)
    (x : String) :
    (l.foldl (fun m s => m.insert s ()) init).contains x = true ↔
      init.contains x = true ∨ x ∈ l := by
  induction l generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, ih, Std.HashMap.contains_insert, Bool.or_eq_true, beq_iff_eq,
      List.mem_cons]
    constructor
    · rintro ((rfl | hinit) | hrest)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hinit
      · exact Or.inr (Or.inr hrest)
    · rintro (hinit | rfl | hrest)
      · exact Or.inl (Or.inr hinit)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr hrest

private theorem mkStringSet_contains_iff (xs : Array String) (x : String) :
    (mkStringSet xs).contains x = true ↔ x ∈ xs.toList := by
  unfold mkStringSet
  rw [← Array.foldl_toList, foldl_insert_unit_contains_iff]
  simp

private theorem foldl_push_if_isEmpty_iff {α : Type} (l : List α) (pred : α → Bool)
    (msg : α → String) (init : Array String) :
    (l.foldl (fun acc x => if pred x then acc.push (msg x) else acc) init).isEmpty = true ↔
      init.isEmpty = true ∧ ∀ x ∈ l, pred x = false := by
  induction l generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, ih, List.mem_cons, forall_eq_or_imp]
    cases hp : pred a with
    | true =>
      simp
    | false =>
      simp

private theorem foldl_curMembership_isEmpty_iff (l : List (String × RatchetEntry))
    (checkedSet excludedSet : Std.HashMap String Unit) (init : Array String) :
    (l.foldl (fun acc (f, _) =>
      if excludedSet.contains f then
        acc.push s!"checked-in ratchet contains excluded file '{f}'"
      else if !checkedSet.contains f then
        acc.push s!"checked-in ratchet contains unknown or untracked file '{f}'"
      else
        acc) init).isEmpty = true ↔
      init.isEmpty = true ∧
        ∀ kv ∈ l, excludedSet.contains kv.1 = false ∧ checkedSet.contains kv.1 = true := by
  induction l generalizing init with
  | nil => simp
  | cons kv rest ih =>
    rcases kv with ⟨f, e⟩
    simp only [List.foldl_cons, ih, List.mem_cons, forall_eq_or_imp]
    cases he : excludedSet.contains f with
    | true =>
      simp
    | false =>
      cases hc : checkedSet.contains f with
      | true =>
        simp
      | false =>
        simp

private theorem foldl_curMono_isEmpty_iff (l : List (String × RatchetEntry))
    (shardSet : Std.HashMap String Unit) (baseRatchet : Std.HashMap String RatchetEntry)
    (init : Array String) :
    (l.foldl (fun acc (f, curEntry) =>
      if !shardSet.contains f then
        acc ++ checkMonotonicFile f curEntry.fingerprints curEntry.comments curEntry.lines baseRatchet[f]?
      else
        acc) init).isEmpty = true ↔
      init.isEmpty = true ∧
        ∀ kv ∈ l, shardSet.contains kv.1 = false →
          (checkMonotonicFile kv.1 kv.2.fingerprints kv.2.comments kv.2.lines baseRatchet[kv.1]?).isEmpty = true := by
  induction l generalizing init with
  | nil => simp
  | cons kv rest ih =>
    rcases kv with ⟨f, e⟩
    simp only [List.foldl_cons, ih, List.mem_cons, forall_eq_or_imp]
    cases hs : shardSet.contains f with
    | true =>
      simp
    | false =>
      simp [array_append_isEmpty, and_assoc]

private theorem foldl_analyses_snd_contains_iff (l : List FileAnalysis)
    (currentRatchet : Std.HashMap String RatchetEntry)
    (baseRatchet? : Option (Std.HashMap String RatchetEntry))
    (shard : ShardSpec) (shardSet : Std.HashMap String Unit)
    (initErr : Array String) (initSeen : Std.HashMap String Unit) (x : String) :
    (l.foldl (fun (acc, seen) a =>
      let acc1 :=
        if !shardSet.contains a.file then
          acc.push s!"unexpected analysis for '{a.file}' outside shard {shard.index}/{shard.count}"
        else
          acc
      let acc2 :=
        if seen.contains a.file then
          acc1.push s!"duplicate analysis for '{a.file}'"
        else
          acc1
      let acc3 := acc2 ++ checkExactSync a currentRatchet[a.file]?
      let acc4 := match baseRatchet? with
        | some baseRatchet =>
          acc3 ++ checkMonotonicFile a.file a.fingerprints a.comments.size a.lines baseRatchet[a.file]?
        | none => acc3
      (acc4, seen.insert a.file ())) (initErr, initSeen)).2.contains x = true ↔
      initSeen.contains x = true ∨ ∃ a ∈ l, a.file = x := by
  induction l generalizing initErr initSeen with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, ih, Std.HashMap.contains_insert, Bool.or_eq_true, beq_iff_eq,
      List.mem_cons]
    constructor
    · rintro ((rfl | hseen) | ⟨b, hb, rfl⟩)
      · exact Or.inr ⟨a, Or.inl rfl, rfl⟩
      · exact Or.inl hseen
      · exact Or.inr ⟨b, Or.inr hb, rfl⟩
    · rintro (hseen | ⟨b, rfl | hb, rfl⟩)
      · exact Or.inl (Or.inr hseen)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨b, hb, rfl⟩

private theorem foldl_analyses_fst_isEmpty_iff (l : List FileAnalysis)
    (currentRatchet : Std.HashMap String RatchetEntry)
    (baseRatchet? : Option (Std.HashMap String RatchetEntry))
    (shard : ShardSpec) (shardSet : Std.HashMap String Unit)
    (initErr : Array String) (initSeen : Std.HashMap String Unit) :
    (l.foldl (fun (acc, seen) a =>
      let acc1 :=
        if !shardSet.contains a.file then
          acc.push s!"unexpected analysis for '{a.file}' outside shard {shard.index}/{shard.count}"
        else
          acc
      let acc2 :=
        if seen.contains a.file then
          acc1.push s!"duplicate analysis for '{a.file}'"
        else
          acc1
      let acc3 := acc2 ++ checkExactSync a currentRatchet[a.file]?
      let acc4 := match baseRatchet? with
        | some baseRatchet =>
          acc3 ++ checkMonotonicFile a.file a.fingerprints a.comments.size a.lines baseRatchet[a.file]?
        | none => acc3
      (acc4, seen.insert a.file ())) (initErr, initSeen)).1.isEmpty = true ↔
      initErr.isEmpty = true ∧
      (l.map (·.file)).Nodup ∧
      (∀ a ∈ l, initSeen.contains a.file = false) ∧
      (∀ a ∈ l, shardSet.contains a.file = true ∧
        (checkExactSync a currentRatchet[a.file]?).isEmpty = true ∧
        ∀ base, baseRatchet? = some base →
          (checkMonotonicFile a.file a.fingerprints a.comments.size a.lines base[a.file]?).isEmpty = true) := by
  induction l generalizing initErr initSeen with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, ih, List.map_cons, List.nodup_cons, List.mem_cons,
      forall_eq_or_imp]
    have hstepErr :
        (match baseRatchet? with
          | some baseRatchet =>
            ((if initSeen.contains a.file then
                (if !shardSet.contains a.file then
                    initErr.push s!"unexpected analysis for '{a.file}' outside shard {shard.index}/{shard.count}"
                  else initErr).push s!"duplicate analysis for '{a.file}'"
              else if !shardSet.contains a.file then
                initErr.push s!"unexpected analysis for '{a.file}' outside shard {shard.index}/{shard.count}"
              else initErr) ++ checkExactSync a currentRatchet[a.file]?) ++
              checkMonotonicFile a.file a.fingerprints a.comments.size a.lines baseRatchet[a.file]?
          | none =>
            (if initSeen.contains a.file then
                (if !shardSet.contains a.file then
                    initErr.push s!"unexpected analysis for '{a.file}' outside shard {shard.index}/{shard.count}"
                  else initErr).push s!"duplicate analysis for '{a.file}'"
              else if !shardSet.contains a.file then
                initErr.push s!"unexpected analysis for '{a.file}' outside shard {shard.index}/{shard.count}"
              else initErr) ++ checkExactSync a currentRatchet[a.file]?).isEmpty = true ↔
        initErr.isEmpty = true ∧
        shardSet.contains a.file = true ∧
        initSeen.contains a.file = false ∧
        (checkExactSync a currentRatchet[a.file]?).isEmpty = true ∧
        ∀ base, baseRatchet? = some base →
          (checkMonotonicFile a.file a.fingerprints a.comments.size a.lines base[a.file]?).isEmpty = true := by
      cases baseRatchet? with
      | none =>
        cases hsh : shardSet.contains a.file <;> cases hsn : initSeen.contains a.file <;>
          simp [array_append_isEmpty]
      | some base =>
        cases hsh : shardSet.contains a.file <;> cases hsn : initSeen.contains a.file <;>
          simp [array_append_isEmpty]
    rw [hstepErr]
    have hseenRest :
        (∀ b ∈ rest, (initSeen.insert a.file ()).contains b.file = false) ↔
        (a.file ∉ rest.map (·.file) ∧ ∀ b ∈ rest, initSeen.contains b.file = false) := by
      simp only [Std.HashMap.contains_insert, Bool.or_eq_false_iff, beq_eq_false_iff_ne,
        List.mem_map, not_exists, not_and]
      constructor
      · intro h
        exact ⟨fun b hb hEq => (h b hb).1 hEq.symm, fun b hb => (h b hb).2⟩
      · rintro ⟨hnot, hinit⟩ b hb
        exact ⟨fun hEq => hnot b hb hEq.symm, hinit b hb⟩
    rw [hseenRest]
    constructor
    · rintro ⟨⟨hinit, hsh, hsn, hsync, hmono⟩, hndRest, ⟨hnotIn, hseenRest'⟩, hallRest⟩
      exact ⟨hinit, ⟨hnotIn, hndRest⟩, ⟨hsn, hseenRest'⟩, ⟨⟨hsh, hsync, hmono⟩, hallRest⟩⟩
    · rintro ⟨hinit, ⟨hnotIn, hndRest⟩, ⟨hsn, hseenRest'⟩, ⟨⟨hsh, hsync, hmono⟩, hallRest⟩⟩
      exact ⟨⟨hinit, hsh, hsn, hsync, hmono⟩, hndRest, ⟨hnotIn, hseenRest'⟩, hallRest⟩

private theorem checkMonotonicFile_of_exactSync (a : FileAnalysis) (cur : RatchetEntry)
    (baseEntry? : Option RatchetEntry)
    (hsync : (checkExactSync a (some cur)).isEmpty = true)
    (hmono : (checkMonotonicFile a.file a.fingerprints a.comments.size a.lines baseEntry?).isEmpty = true) :
    (checkMonotonicFile a.file cur.fingerprints cur.comments cur.lines baseEntry?).isEmpty = true := by
  have hsyncProps :
      cur.lines = a.lines ∧
      ∀ fp, a.fingerprints.values.toList.count fp = cur.fingerprints.values.toList.count fp := by
    unfold checkExactSync at hsync
    dsimp only [Id.run, pure, bind, Id.instMonad] at hsync
    cases h1 : (cur.comments != a.comments.size) with
    | true =>
      rw [h1] at hsync
      cases h2 : (cur.lines != a.lines) <;>
        cases h3 : ((Core.missingFrom a.fingerprints cur.fingerprints).isEmpty &&
          (Core.missingFrom cur.fingerprints a.fingerprints).isEmpty) <;>
        simp [h2, h3] at hsync
    | false =>
      rw [h1] at hsync
      cases h2 : (cur.lines != a.lines) with
      | true =>
        rw [h2] at hsync
        cases h3 : ((Core.missingFrom a.fingerprints cur.fingerprints).isEmpty &&
          (Core.missingFrom cur.fingerprints a.fingerprints).isEmpty) <;>
          simp [h3] at hsync
      | false =>
        rw [h2] at hsync
        cases h3 : ((Core.missingFrom a.fingerprints cur.fingerprints).isEmpty &&
          (Core.missingFrom cur.fingerprints a.fingerprints).isEmpty) with
        | false =>
          rw [h3] at hsync
          simp at hsync
        | true =>
          exact ⟨bne_eq_false_iff_eq.mp h2, (Core.missingFrom_both_isEmpty_iff _ _).mp h3⟩
  have hmonoProps :
      (∀ fp, a.fingerprints.values.toList.count fp ≤
        (match baseEntry? with | some e => e.fingerprints | none => Core.SortedFingerprints.empty).values.toList.count fp) ∧
      a.lines ≤ (match baseEntry? with | some e => e.lines | none => 0) := by
    unfold checkMonotonicFile at hmono
    dsimp only [Id.run, pure, bind, Id.instMonad] at hmono
    cases baseEntry? with
    | none =>
      dsimp only at hmono ⊢
      cases h1 : (Core.missingFrom a.fingerprints Core.SortedFingerprints.empty).isEmpty with
      | false =>
        rw [h1] at hmono
        by_cases h2 : a.lines > 0 <;> simp [h2] at hmono
      | true =>
        rw [h1] at hmono
        by_cases h2 : a.lines > 0
        · simp [h2] at hmono
        · exact ⟨(Core.missingFrom_isEmpty_iff _ _).mp h1, Nat.le_of_not_lt h2⟩
    | some e =>
      dsimp only at hmono ⊢
      cases h1 : (Core.missingFrom a.fingerprints e.fingerprints).isEmpty with
      | false =>
        rw [h1] at hmono
        by_cases h2 : a.lines > e.lines <;> simp [h2] at hmono
      | true =>
        rw [h1] at hmono
        by_cases h2 : a.lines > e.lines
        · simp [h2] at hmono
        · exact ⟨(Core.missingFrom_isEmpty_iff _ _).mp h1, Nat.le_of_not_lt h2⟩
  unfold checkMonotonicFile
  dsimp only [Id.run, pure, bind, Id.instMonad]
  cases baseEntry? with
  | none =>
    dsimp only at hmonoProps ⊢
    have h1 : (Core.missingFrom cur.fingerprints Core.SortedFingerprints.empty).isEmpty = true :=
      (Core.missingFrom_isEmpty_iff _ _).mpr fun fp => by
        rw [← hsyncProps.2 fp]
        exact hmonoProps.1 fp
    have h2 : ¬ cur.lines > 0 := by omega
    simp [h1, h2]
  | some e =>
    dsimp only at hmonoProps ⊢
    have h1 : (Core.missingFrom cur.fingerprints e.fingerprints).isEmpty = true :=
      (Core.missingFrom_isEmpty_iff _ _).mpr fun fp => by
        rw [← hsyncProps.2 fp]
        exact hmonoProps.1 fp
    have h2 : ¬ cur.lines > e.lines := by omega
    simp [h1, h2]

private theorem checkMonotonicFile_empty (f : String) (baseEntry? : Option RatchetEntry) :
    checkMonotonicFile f Core.SortedFingerprints.empty 0 0 baseEntry? = #[] := by
  have h1 : (Core.missingFrom Core.SortedFingerprints.empty
      (match baseEntry? with | some e => e.fingerprints | none => Core.SortedFingerprints.empty)).isEmpty = true := by
    apply (Core.missingFrom_isEmpty_iff _ _).mpr
    intro a
    simp [Core.SortedFingerprints.empty]
  unfold checkMonotonicFile
  dsimp only [Id.run, pure, bind, Id.instMonad]
  cases baseEntry? with
  | none =>
    dsimp only at h1 ⊢
    simp [h1]
  | some e =>
    dsimp only at h1 ⊢
    have h2 : ¬ (0 > e.lines) := by omega
    simp [h1, h2]

theorem validateShardCheck_ok_iff (analyses : Array FileAnalysis)
    (checkedFiles excludedFiles : Array String)
    (currentRatchet : Std.HashMap String RatchetEntry)
    (baseRatchet? : Option (Std.HashMap String RatchetEntry))
    (shard : ShardSpec) :
    validateShardCheck analyses checkedFiles excludedFiles currentRatchet baseRatchet? shard = .ok () ↔
      checkedFiles.toList.Nodup ∧
      (∀ f e, currentRatchet[f]? = some e → f ∉ excludedFiles.toList ∧ f ∈ checkedFiles.toList) ∧
      (∀ base, baseRatchet? = some base →
        (∀ f e, base[f]? = some e → f ∉ excludedFiles.toList) ∧
        (∀ f e, currentRatchet[f]? = some e →
          (checkMonotonicFile f e.fingerprints e.comments e.lines base[f]?).isEmpty = true)) ∧
      (analyses.toList.map (·.file)).Nodup ∧
      (∀ a ∈ analyses.toList, a.file ∈ (selectShardFiles shard checkedFiles).toList) ∧
      (∀ f ∈ (selectShardFiles shard checkedFiles).toList, ∃ a ∈ analyses.toList, a.file = f) ∧
      (∀ a ∈ analyses.toList,
        (checkExactSync a currentRatchet[a.file]?).isEmpty = true ∧
        ∀ base, baseRatchet? = some base →
          (checkMonotonicFile a.file a.fingerprints a.comments.size a.lines base[a.file]?).isEmpty = true) := by
  unfold validateShardCheck
  dsimp only
  have hok_iff : ∀ errs : Array String,
      (if errs.isEmpty = true then Except.ok () else Except.error (String.intercalate "\n" errs.toList)) = .ok () ↔
        errs.isEmpty = true := by
    intro errs
    cases errs.isEmpty <;> simp
  rw [hok_iff]
  repeat rw [array_append_isEmpty]
  simp only [Bool.and_eq_true]
  have hdup :
      ((match firstDuplicateSorted (sortCheckedFiles checkedFiles).toList with
        | some dup => #[s!"duplicate checked file '{dup}'"]
        | none => #[]).isEmpty = true) ↔ checkedFiles.toList.Nodup := by
    cases hd : firstDuplicateSorted (sortCheckedFiles checkedFiles).toList with
    | some dup =>
      have hne : (#[s!"duplicate checked file '{dup}'"] : Array String).isEmpty = false := rfl
      rw [hne]
      constructor
      · intro h; cases h
      · intro hnd
        have hndSorted := (sortCheckedFiles_perm checkedFiles).nodup_iff.mpr hnd
        have hnone := (firstDuplicateSorted_eq_none_iff (sortCheckedFiles_sorted checkedFiles)).mpr hndSorted
        rw [hd] at hnone
        cases hnone
    | none =>
      simp only [Array.isEmpty_empty, true_iff]
      have hndSorted := (firstDuplicateSorted_eq_none_iff (sortCheckedFiles_sorted checkedFiles)).mp hd
      exact (sortCheckedFiles_perm checkedFiles).nodup_iff.mp hndSorted
  have hcur :
      ((currentRatchet.toList.foldl (init := #[]) fun acc (f, _) =>
        if (mkStringSet excludedFiles).contains f then
          acc.push s!"checked-in ratchet contains excluded file '{f}'"
        else if !(mkStringSet checkedFiles).contains f then
          acc.push s!"checked-in ratchet contains unknown or untracked file '{f}'"
        else acc).isEmpty = true) ↔
      (∀ f e, currentRatchet[f]? = some e → f ∉ excludedFiles.toList ∧ f ∈ checkedFiles.toList) := by
    rw [foldl_curMembership_isEmpty_iff]
    simp only [Array.isEmpty_empty, true_and]
    constructor
    · intro h f e hget
      have hpair := h (f, e) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hget)
      refine ⟨?_, (mkStringSet_contains_iff checkedFiles f).mp hpair.2⟩
      intro hm
      rw [(mkStringSet_contains_iff excludedFiles f).mpr hm] at hpair
      exact Bool.noConfusion hpair.1
    · rintro h ⟨f, e⟩ hmem
      have ⟨hnotExcl, hchecked⟩ := h f e (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hmem)
      exact ⟨Bool.eq_false_iff.mpr fun hc => hnotExcl ((mkStringSet_contains_iff excludedFiles f).mp hc),
        (mkStringSet_contains_iff checkedFiles f).mpr hchecked⟩
  rw [hdup, hcur]
  rw [← Array.foldl_toList (xs := analyses), ← Array.foldl_toList]
  have hana := foldl_analyses_fst_isEmpty_iff analyses.toList currentRatchet baseRatchet? shard
    (mkStringSet (selectShardFiles shard checkedFiles)) #[] {}
  have hmiss :
      ((selectShardFiles shard checkedFiles).toList.foldl (init := #[])
        (fun acc f =>
          if !(analyses.toList.foldl (fun (acc, seen) a =>
            let acc1 :=
              if !(mkStringSet (selectShardFiles shard checkedFiles)).contains a.file then
                acc.push s!"unexpected analysis for '{a.file}' outside shard {shard.index}/{shard.count}"
              else acc
            let acc2 :=
              if seen.contains a.file then acc1.push s!"duplicate analysis for '{a.file}'" else acc1
            let acc3 := acc2 ++ checkExactSync a currentRatchet[a.file]?
            let acc4 := match baseRatchet? with
              | some baseRatchet =>
                acc3 ++ checkMonotonicFile a.file a.fingerprints a.comments.size a.lines baseRatchet[a.file]?
              | none => acc3
            (acc4, seen.insert a.file ())) (#[], ({} : Std.HashMap String Unit))).2.contains f then
            acc.push s!"missing analysis for shard {shard.index}/{shard.count} file '{f}'"
          else acc)).isEmpty = true ↔
      ∀ f ∈ (selectShardFiles shard checkedFiles).toList, ∃ a ∈ analyses.toList, a.file = f := by
    rw [foldl_push_if_isEmpty_iff]
    simp only [Array.isEmpty_empty, true_and, Bool.not_eq_false',
      foldl_analyses_snd_contains_iff]
    constructor
    · intro h f hf
      rcases h f hf with hEmp | hex
      · simp at hEmp
      · exact hex
    · intro h f hf
      exact Or.inr (h f hf)
  have hbase :
      (((match baseRatchet? with
        | none => (#[] : Array String)
        | some baseRatchet =>
          (baseRatchet.toList.foldl (init := (#[] : Array String)) fun (acc : Array String) (kv : String × RatchetEntry) =>
            if (mkStringSet excludedFiles).contains kv.1 then
              acc.push s!"cannot exclude '{kv.1}' because merge-base ratchet still tracks comments in it"
            else acc) ++
          (currentRatchet.toList.foldl (init := (#[] : Array String)) fun (acc : Array String) (kv : String × RatchetEntry) =>
            if !(mkStringSet (selectShardFiles shard checkedFiles)).contains kv.1 then
              acc ++ checkMonotonicFile kv.1 kv.2.fingerprints kv.2.comments kv.2.lines baseRatchet[kv.1]?
            else acc))).isEmpty = true) ↔
      ∀ base, baseRatchet? = some base →
        (∀ f e, base[f]? = some e → f ∉ excludedFiles.toList) ∧
        (∀ f e, currentRatchet[f]? = some e → f ∉ (selectShardFiles shard checkedFiles).toList →
          (checkMonotonicFile f e.fingerprints e.comments e.lines base[f]?).isEmpty = true) := by
    cases baseRatchet? with
    | none => simp
    | some base =>
      simp only [array_append_isEmpty, Bool.and_eq_true, Option.some.injEq]
      rw [foldl_push_if_isEmpty_iff, foldl_curMono_isEmpty_iff]
      simp only [Array.isEmpty_empty, true_and]
      constructor
      · rintro ⟨hexcl, hmono⟩ base' hEq
        cases hEq
        refine ⟨fun f e hget hm => ?_, fun f e hget hnotSh => ?_⟩
        · have hf := hexcl (f, e) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hget)
          rw [(mkStringSet_contains_iff excludedFiles f).mpr hm] at hf
          cases hf
        · have hsf : (mkStringSet (selectShardFiles shard checkedFiles)).contains f = false :=
            Bool.eq_false_iff.mpr fun hc => hnotSh ((mkStringSet_contains_iff _ f).mp hc)
          exact hmono (f, e) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hget) hsf
      · intro h
        have ⟨hexcl, hmono⟩ := h base rfl
        refine ⟨?_, ?_⟩
        · rintro ⟨f, e⟩ hmem
          exact Bool.eq_false_iff.mpr fun hc =>
            hexcl f e (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hmem)
              ((mkStringSet_contains_iff excludedFiles f).mp hc)
        · rintro ⟨f, e⟩ hmem hsf
          refine hmono f e (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hmem) fun hm => ?_
          rw [(mkStringSet_contains_iff _ f).mpr hm] at hsf
          cases hsf
  change
    ((((checkedFiles.toList.Nodup ∧
      ∀ f e, currentRatchet[f]? = some e → f ∉ excludedFiles.toList ∧ f ∈ checkedFiles.toList) ∧
      (match baseRatchet? with
        | none => (#[] : Array String)
        | some baseRatchet =>
          (baseRatchet.toList.foldl (init := (#[] : Array String)) fun (acc : Array String) (kv : String × RatchetEntry) =>
            if (mkStringSet excludedFiles).contains kv.1 then
              acc.push s!"cannot exclude '{kv.1}' because merge-base ratchet still tracks comments in it"
            else acc) ++
          (currentRatchet.toList.foldl (init := (#[] : Array String)) fun (acc : Array String) (kv : String × RatchetEntry) =>
            if !(mkStringSet (selectShardFiles shard checkedFiles)).contains kv.1 then
              acc ++ checkMonotonicFile kv.1 kv.2.fingerprints kv.2.comments kv.2.lines baseRatchet[kv.1]?
            else acc)).isEmpty = true) ∧
      (analyses.toList.foldl (fun (acc, seen) a =>
        let acc1 :=
          if !(mkStringSet (selectShardFiles shard checkedFiles)).contains a.file then
            acc.push s!"unexpected analysis for '{a.file}' outside shard {shard.index}/{shard.count}"
          else acc
        let acc2 :=
          if seen.contains a.file then acc1.push s!"duplicate analysis for '{a.file}'" else acc1
        let acc3 := acc2 ++ checkExactSync a currentRatchet[a.file]?
        let acc4 := match baseRatchet? with
          | some baseRatchet =>
            acc3 ++ checkMonotonicFile a.file a.fingerprints a.comments.size a.lines baseRatchet[a.file]?
          | none => acc3
        (acc4, seen.insert a.file ())) (#[], ({} : Std.HashMap String Unit))).1.isEmpty = true) ∧
      ((selectShardFiles shard checkedFiles).toList.foldl (init := #[])
        (fun acc f =>
          if !(analyses.toList.foldl (fun (acc, seen) a =>
            let acc1 :=
              if !(mkStringSet (selectShardFiles shard checkedFiles)).contains a.file then
                acc.push s!"unexpected analysis for '{a.file}' outside shard {shard.index}/{shard.count}"
              else acc
            let acc2 :=
              if seen.contains a.file then acc1.push s!"duplicate analysis for '{a.file}'" else acc1
            let acc3 := acc2 ++ checkExactSync a currentRatchet[a.file]?
            let acc4 := match baseRatchet? with
              | some baseRatchet =>
                acc3 ++ checkMonotonicFile a.file a.fingerprints a.comments.size a.lines baseRatchet[a.file]?
              | none => acc3
            (acc4, seen.insert a.file ())) (#[], ({} : Std.HashMap String Unit))).2.contains f then
            acc.push s!"missing analysis for shard {shard.index}/{shard.count} file '{f}'"
          else acc)).isEmpty = true) ↔ _
  rw [hana, hmiss, hbase]
  simp only [Array.isEmpty_empty, true_and, mkStringSet_contains_iff]
  constructor
  · rintro ⟨⟨⟨⟨hnd, hcurOk⟩, hbaseOk⟩, ⟨hndAna, _, hAllAna⟩⟩, hcov⟩
    refine ⟨hnd, hcurOk, ?_, hndAna, fun a ha => (hAllAna a ha).1, hcov,
      fun a ha => (hAllAna a ha).2⟩
    intro base hbaseEq
    have ⟨hexclBase, hmonoOff⟩ := hbaseOk base hbaseEq
    refine ⟨hexclBase, fun f e hcurGet => ?_⟩
    by_cases hsh : f ∈ (selectShardFiles shard checkedFiles).toList
    · rcases hcov f hsh with ⟨a, haMem, haFile⟩
      have ⟨hsync, hmonoA⟩ := (hAllAna a haMem).2
      rw [haFile, hcurGet] at hsync
      have hma := hmonoA base hbaseEq
      rw [haFile] at hma
      have hres := checkMonotonicFile_of_exactSync a e base[f]? hsync (by rw [haFile]; exact hma)
      rw [haFile] at hres
      exact hres
    · exact hmonoOff f e hcurGet hsh
  · rintro ⟨hnd, hcurOk, hbaseOk, hndAna, hinShard, hcov, hPerAna⟩
    refine ⟨⟨⟨⟨hnd, hcurOk⟩, ?_⟩, ⟨hndAna, (fun _ _ => by simp), fun a ha => ⟨hinShard a ha, hPerAna a ha⟩⟩⟩, hcov⟩
    intro base hbaseEq
    have ⟨hexclBase, hmonoAll⟩ := hbaseOk base hbaseEq
    exact ⟨hexclBase, fun f e hcurGet _ => hmonoAll f e hcurGet⟩

private theorem forIn_except_congr {α β : Type} (l : List α) (init : β)
    (f g : α → β → Except String (ForInStep β)) (h : ∀ x s, f x s = g x s) :
    forIn l init f = forIn l init g := by
  congr 1; funext x s; exact h x s

private theorem forIn_yield_isEmpty_iff {α : Type} (l : List α)
    (step : α → Array String → Array String)
    (hstep : ∀ x errs, (step x errs).isEmpty = true ↔ errs.isEmpty = true ∧ (step x #[]).isEmpty = true)
    (init : Array String) :
    ∃ out, forIn (m := Except String) l init (fun x errs => Except.ok (ForInStep.yield (step x errs))) =
      Except.ok out ∧ (out.isEmpty = true ↔ init.isEmpty = true ∧ ∀ x ∈ l, (step x #[]).isEmpty = true) := by
  induction l generalizing init with
  | nil => exact ⟨init, rfl, by simp⟩
  | cons a rest ih =>
    rw [List.forIn_cons]
    dsimp only [bind, Except.bind]
    rcases ih (step a init) with ⟨out, hout, hiff⟩
    refine ⟨out, hout, ?_⟩
    rw [hiff, hstep a init]
    simp [and_assoc]

private theorem forIn_analyses_yield_isEmpty_iff (l : List FileAnalysis)
    (step : FileAnalysis → Array String → Array String)
    (hstep : ∀ a errs, (step a errs).isEmpty = true ↔ errs.isEmpty = true ∧ (step a #[]).isEmpty = true)
    (initErr : Array String) (initMap : Std.HashMap String FileAnalysis) :
    ∃ out outMap,
      forIn (m := Except String) l (initErr, initMap)
        (fun a s => Except.ok (ForInStep.yield (step a s.1, s.2.insert a.file a))) =
      Except.ok (out, outMap) ∧
      (out.isEmpty = true ↔ initErr.isEmpty = true ∧ ∀ a ∈ l, (step a #[]).isEmpty = true) := by
  induction l generalizing initErr initMap with
  | nil => exact ⟨initErr, initMap, rfl, by simp⟩
  | cons a rest ih =>
    rw [List.forIn_cons]
    dsimp only [bind, Except.bind]
    rcases ih (step a initErr) (initMap.insert a.file a) with ⟨out, outMap, hout, hiff⟩
    refine ⟨out, outMap, hout, ?_⟩
    rw [hiff, hstep a initErr]
    simp [and_assoc]

private theorem unless_empty_ok_iff (errs : Array String) :
    (if errs.isEmpty = true then Except.ok () else Except.error (String.intercalate "\n" errs.toList)) =
      Except.ok () ↔ errs.isEmpty = true := by
  cases errs.isEmpty <;> simp

private theorem validateCheck_none_ok_iff
    (analyses : Array FileAnalysis) (checkedFiles excludedFiles : Array String)
    (currentRatchet : Std.HashMap String RatchetEntry)
    (baseRatchet? : Option (Std.HashMap String RatchetEntry)) :
    validateCheck analyses checkedFiles excludedFiles currentRatchet baseRatchet? none = .ok () ↔
      (∀ f e, currentRatchet[f]? = some e → f ∉ excludedFiles.toList ∧ f ∈ checkedFiles.toList) ∧
      (∀ base, baseRatchet? = some base → ∀ f e, base[f]? = some e → f ∉ excludedFiles.toList) ∧
      (∀ a ∈ analyses.toList,
        (checkExactSync a currentRatchet[a.file]?).isEmpty = true ∧
        ∀ base, baseRatchet? = some base →
          (checkMonotonicFile a.file a.fingerprints a.comments.size a.lines base[a.file]?).isEmpty = true) := by
  unfold validateCheck
  dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  let curStep : String × RatchetEntry → Array String → Array String := fun kv errs =>
    if excludedFiles.contains kv.1 = true then
      errs.push s!"checked-in ratchet contains excluded file '{kv.1}'"
    else if checkedFiles.contains kv.1 = true then errs
    else errs.push s!"checked-in ratchet contains unknown or untracked file '{kv.1}'"
  rcases forIn_yield_isEmpty_iff currentRatchet.toList curStep
      (fun ⟨f, _⟩ errs => by
        dsimp only [curStep]
        cases excludedFiles.contains f <;> cases checkedFiles.contains f <;> simp) #[] with
    ⟨errs1, herrs1, hiff1⟩
  rw [forIn_except_congr currentRatchet.toList #[] _
    (fun kv errs => Except.ok (ForInStep.yield (curStep kv errs)))
    (fun ⟨f, _⟩ errs => by
      dsimp only [curStep]
      cases excludedFiles.contains f <;> cases checkedFiles.contains f <;> rfl)]
  rw [herrs1]
  dsimp only [bind, Except.bind]
  have hcur_iff :
      errs1.isEmpty = true ↔
        ∀ f e, currentRatchet[f]? = some e → f ∉ excludedFiles.toList ∧ f ∈ checkedFiles.toList := by
    rw [hiff1]
    simp only [Array.isEmpty_empty, true_and]
    constructor
    · intro h f e hget
      have hstep := h (f, e) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hget)
      dsimp only [curStep] at hstep
      cases hexcl : excludedFiles.contains f with
      | true =>
        rw [hexcl] at hstep
        simp at hstep
      | false =>
        rw [hexcl] at hstep
        cases hchk : checkedFiles.contains f with
        | false =>
          rw [hchk] at hstep
          simp at hstep
        | true =>
          exact ⟨by simpa [Array.contains_iff_mem] using hexcl,
            by simpa [Array.contains_iff_mem] using hchk⟩
    · rintro h ⟨f, e⟩ hmem
      have ⟨hnotExcl, hchecked⟩ := h f e (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hmem)
      dsimp only [curStep]
      have hexcl : excludedFiles.contains f = false :=
        Bool.eq_false_iff.mpr fun hc => hnotExcl (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hc))
      have hchk : checkedFiles.contains f = true :=
        Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hchecked)
      rw [hexcl, hchk]
      simp
  cases baseRatchet? with
  | none =>
    dsimp only
    rw [← Array.forIn_toList]
    let anaStep : FileAnalysis → Array String → Array String := fun a errs =>
      errs ++ checkExactSync a currentRatchet[a.file]?
    rcases forIn_analyses_yield_isEmpty_iff analyses.toList anaStep
        (fun a errs => by simp [anaStep, array_append_isEmpty]) errs1 {} with
      ⟨errs3, _, herrs3, hiff3⟩
    rw [forIn_except_congr analyses.toList (errs1, ({} : Std.HashMap String FileAnalysis)) _
      (fun a s => Except.ok (ForInStep.yield (anaStep a s.1, s.2.insert a.file a)))
      (fun a s => rfl)]
    rw [herrs3]
    dsimp only [bind, Except.bind]
    rw [unless_empty_ok_iff, hiff3, hcur_iff]
    simp only [anaStep, Array.empty_append, reduceCtorEq, false_implies, implies_true, and_true, true_and]
  | some baseRatchet =>
    dsimp only
    let baseStep : String × RatchetEntry → Array String → Array String := fun kv errs =>
      if excludedFiles.contains kv.1 = true then
        errs.push s!"cannot exclude '{kv.1}' because merge-base ratchet still tracks comments in it"
      else errs
    rcases forIn_yield_isEmpty_iff baseRatchet.toList baseStep
        (fun ⟨f, _⟩ errs => by dsimp only [baseStep]; cases excludedFiles.contains f <;> simp) errs1 with
      ⟨errs2, herrs2, hiff2⟩
    rw [forIn_except_congr baseRatchet.toList errs1 _
      (fun kv errs => Except.ok (ForInStep.yield (baseStep kv errs)))
      (fun ⟨f, _⟩ errs => by dsimp only [baseStep]; cases excludedFiles.contains f <;> rfl)]
    rw [herrs2]
    dsimp only [bind, Except.bind]
    rw [← Array.forIn_toList]
    let anaStep : FileAnalysis → Array String → Array String := fun a errs =>
      (errs ++ checkExactSync a currentRatchet[a.file]?) ++
        checkMonotonicFile a.file a.fingerprints a.comments.size a.lines baseRatchet[a.file]?
    rcases forIn_analyses_yield_isEmpty_iff analyses.toList anaStep
        (fun a errs => by simp [anaStep, array_append_isEmpty]) errs2 {} with
      ⟨errs3, liveMap, herrs3, hiff3⟩
    rw [forIn_except_congr analyses.toList (errs2, ({} : Std.HashMap String FileAnalysis)) _
      (fun a s => Except.ok (ForInStep.yield (anaStep a s.1, s.2.insert a.file a)))
      (fun a s => rfl)]
    rw [herrs3]
    dsimp only [bind, Except.bind]
    let missStep : String × RatchetEntry → Array String → Array String := fun kv errs =>
      if liveMap.contains kv.1 = true then errs
      else errs ++ checkMonotonicFile kv.1 Core.SortedFingerprints.empty 0 0 baseRatchet[kv.1]?
    rcases forIn_yield_isEmpty_iff baseRatchet.toList missStep
        (fun ⟨f, _⟩ errs => by dsimp only [missStep]; cases liveMap.contains f <;> simp [checkMonotonicFile_empty]) errs3 with
      ⟨errs4, herrs4, hiff4⟩
    rw [forIn_except_congr baseRatchet.toList errs3 _
      (fun kv errs => Except.ok (ForInStep.yield (missStep kv errs)))
      (fun ⟨f, _⟩ errs => by dsimp only [missStep]; cases liveMap.contains f <;> rfl)]
    rw [herrs4]
    dsimp only [bind, Except.bind]
    have hmissAll : ∀ x ∈ baseRatchet.toList, (missStep x #[]).isEmpty = true := by
      rintro ⟨f, _⟩ _
      dsimp only [missStep]
      cases liveMap.contains f <;> simp [checkMonotonicFile_empty]
    have hbase_iff :
        (∀ kv ∈ baseRatchet.toList, (baseStep kv #[]).isEmpty = true) ↔
          ∀ f e, baseRatchet[f]? = some e → f ∉ excludedFiles.toList := by
      constructor
      · intro h f e hget
        have hstep := h (f, e) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hget)
        dsimp only [baseStep] at hstep
        cases hexcl : excludedFiles.contains f with
        | true =>
          rw [hexcl] at hstep
          simp at hstep
        | false =>
          simpa [Array.contains_iff_mem] using hexcl
      · rintro h ⟨f, e⟩ hmem
        have hnotExcl := h f e (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hmem)
        dsimp only [baseStep]
        have hexcl : excludedFiles.contains f = false :=
          Bool.eq_false_iff.mpr fun hc => hnotExcl (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hc))
        rw [hexcl]
        simp
    rw [unless_empty_ok_iff, hiff4, hiff3, hiff2, hcur_iff, hbase_iff]
    constructor
    · rintro ⟨⟨⟨hcur, hbase⟩, hana⟩, _⟩
      refine ⟨hcur, ?_, ?_⟩
      · intro base hEq
        cases hEq
        exact hbase
      · intro a ha
        have hp := hana a ha
        simp only [anaStep, Array.empty_append, array_append_isEmpty, Bool.and_eq_true] at hp
        exact ⟨hp.1, fun base hEq => by cases hEq; exact hp.2⟩
    · rintro ⟨hcur, hbase, hana⟩
      refine ⟨⟨⟨hcur, hbase baseRatchet rfl⟩, ?_⟩, hmissAll⟩
      intro a ha
      have hp := hana a ha
      simp only [anaStep, Array.empty_append, array_append_isEmpty, Bool.and_eq_true]
      exact ⟨hp.1, hp.2 baseRatchet rfl⟩

private theorem nodup_flatMap_shards {K : Nat}
    (shardAnalyses : (s : Nat) → s < K → Array FileAnalysis)
    (checkedFiles : Array String) (hnodupChecked : checkedFiles.toList.Nodup)
    (hndShard : ∀ (s : Nat) (hs : s < K), ((shardAnalyses s hs).toList.map (·.file)).Nodup)
    (hinShard : ∀ (s : Nat) (hs : s < K) a, a ∈ (shardAnalyses s hs).toList →
      a.file ∈ (selectShardFiles ⟨s, K, hs⟩ checkedFiles).toList) :
    (((List.range K).attach.flatMap fun p =>
      (shardAnalyses p.1 (List.mem_range.mp p.2)).toList).map (·.file)).Nodup := by
  have haux : ∀ l : List { s : Nat // s ∈ List.range K },
      (l.map Subtype.val).Nodup →
      ((l.flatMap fun p => (shardAnalyses p.1 (List.mem_range.mp p.2)).toList).map (·.file)).Nodup := by
    intro l hl
    induction l with
    | nil => simp
    | cons p rest ih =>
      simp only [List.flatMap_cons, List.map_append, List.nodup_append]
      rw [List.map_cons, List.nodup_cons] at hl
      rcases hl with ⟨hpNotIn, hrestNd⟩
      refine ⟨hndShard p.1 (List.mem_range.mp p.2), ih hrestNd, ?_⟩
      intro f hf1 g hf2 hfg
      subst hfg
      rcases List.mem_map.mp hf1 with ⟨a1, ha1, rfl⟩
      rcases List.mem_map.mp hf2 with ⟨a2, ha2, ha2Eq⟩
      rcases List.mem_flatMap.mp ha2 with ⟨q, hqMem, ha2q⟩
      have h1 := hinShard p.1 (List.mem_range.mp p.2) a1 ha1
      have h2 := hinShard q.1 (List.mem_range.mp q.2) a2 ha2q
      rw [ha2Eq] at h2
      have hpeq : p.1 = q.1 :=
        selectShardFiles_disjoint K checkedFiles hnodupChecked p.1 q.1
          (List.mem_range.mp p.2) (List.mem_range.mp q.2) a1.file h1 h2
      exact hpNotIn (List.mem_map.mpr ⟨q, hqMem, hpeq.symm⟩)
  exact haux (List.range K).attach (by simpa [List.map_attach_eq_pmap] using List.nodup_range)

theorem validateShardCheck_all_shards_implies_validateCheck
    (K : Nat) (hK : K > 0)
    (checkedFiles excludedFiles : Array String)
    (currentRatchet : Std.HashMap String RatchetEntry)
    (baseRatchet? : Option (Std.HashMap String RatchetEntry))
    (shardAnalyses : (s : Nat) → s < K → Array FileAnalysis)
    (hAll : ∀ (s : Nat) (hs : s < K),
      validateShardCheck (shardAnalyses s hs) checkedFiles excludedFiles
        currentRatchet baseRatchet? ⟨s, K, hs⟩ = .ok ()) :
    let allAnalyses : Array FileAnalysis :=
      ((List.range K).attach.flatMap fun p =>
        (shardAnalyses p.1 (List.mem_range.mp p.2)).toList).toArray
    (allAnalyses.toList.map (·.file)).Nodup ∧
    (∀ f, f ∈ checkedFiles.toList ↔ ∃ a ∈ allAnalyses.toList, a.file = f) ∧
    (∀ f ∈ checkedFiles.toList, ∃ a ∈ allAnalyses.toList, a.file = f ∧
      (checkExactSync a currentRatchet[f]?).isEmpty = true ∧
      ∀ base, baseRatchet? = some base →
        (checkMonotonicFile f a.fingerprints a.comments.size a.lines base[f]?).isEmpty = true) ∧
    validateCheck allAnalyses checkedFiles excludedFiles currentRatchet baseRatchet? none = .ok () := by
  intro allAnalyses
  have h0 := (validateShardCheck_ok_iff (shardAnalyses 0 hK) checkedFiles excludedFiles
    currentRatchet baseRatchet? ⟨0, K, hK⟩).mp (hAll 0 hK)
  have hndChecked : checkedFiles.toList.Nodup := h0.1
  have hcurOk := h0.2.1
  have hbaseOk := h0.2.2.1
  have hPerShard : ∀ (s : Nat) (hs : s < K),
      ((shardAnalyses s hs).toList.map (·.file)).Nodup ∧
      (∀ a ∈ (shardAnalyses s hs).toList, a.file ∈ (selectShardFiles ⟨s, K, hs⟩ checkedFiles).toList) ∧
      (∀ f ∈ (selectShardFiles ⟨s, K, hs⟩ checkedFiles).toList, ∃ a ∈ (shardAnalyses s hs).toList, a.file = f) ∧
      (∀ a ∈ (shardAnalyses s hs).toList,
        (checkExactSync a currentRatchet[a.file]?).isEmpty = true ∧
        ∀ base, baseRatchet? = some base →
          (checkMonotonicFile a.file a.fingerprints a.comments.size a.lines base[a.file]?).isEmpty = true) := by
    intro s hs
    have hsOk := (validateShardCheck_ok_iff (shardAnalyses s hs) checkedFiles excludedFiles
      currentRatchet baseRatchet? ⟨s, K, hs⟩).mp (hAll s hs)
    exact hsOk.2.2.2
  have hndAll : (allAnalyses.toList.map (·.file)).Nodup :=
    nodup_flatMap_shards shardAnalyses checkedFiles hndChecked
      (fun s hs => (hPerShard s hs).1)
      (fun s hs a ha => (hPerShard s hs).2.1 a ha)
  have hAllValid : ∀ a ∈ allAnalyses.toList,
      (checkExactSync a currentRatchet[a.file]?).isEmpty = true ∧
      ∀ base, baseRatchet? = some base →
        (checkMonotonicFile a.file a.fingerprints a.comments.size a.lines base[a.file]?).isEmpty = true := by
    intro a ha
    rcases List.mem_flatMap.mp ha with ⟨p, _, hap⟩
    exact (hPerShard p.1 (List.mem_range.mp p.2)).2.2.2 a hap
  have hcov : ∀ f, f ∈ checkedFiles.toList ↔ ∃ a ∈ allAnalyses.toList, a.file = f := by
    intro f
    constructor
    · intro hf
      rcases selectShardFiles_cover K hK checkedFiles f hf with ⟨s, hs, hfSh⟩
      rcases (hPerShard s hs).2.2.1 f hfSh with ⟨a, haMem, haFile⟩
      refine ⟨a, ?_, haFile⟩
      exact List.mem_flatMap.mpr ⟨⟨s, List.mem_range.mpr hs⟩, List.mem_attach _ _, haMem⟩
    · rintro ⟨a, haMem, rfl⟩
      rcases List.mem_flatMap.mp haMem with ⟨p, _, hap⟩
      have hsh := (hPerShard p.1 (List.mem_range.mp p.2)).2.1 a hap
      have hmemSorted := (selectShardList_sublist p.1 K 0 (sortCheckedFiles checkedFiles).toList).subset hsh
      exact (sortCheckedFiles_perm checkedFiles).mem_iff.mp hmemSorted
  refine ⟨hndAll, hcov, ?_, ?_⟩
  · intro f hf
    rcases (hcov f).mp hf with ⟨a, haMem, haFile⟩
    have hv := hAllValid a haMem
    rw [haFile] at hv
    exact ⟨a, haMem, haFile, hv⟩
  · exact (validateCheck_none_ok_iff allAnalyses checkedFiles excludedFiles
      currentRatchet baseRatchet?).mpr ⟨hcurOk, fun base hEq => (hbaseOk base hEq).1, hAllValid⟩

theorem validateCheck_implies_validateShardCheck
    (allAnalyses : Array FileAnalysis) (checkedFiles excludedFiles : Array String)
    (currentRatchet : Std.HashMap String RatchetEntry)
    (baseRatchet? : Option (Std.HashMap String RatchetEntry))
    (shard : ShardSpec)
    (hnodupChecked : checkedFiles.toList.Nodup)
    (hnodupAnalyses : (allAnalyses.toList.map (·.file)).Nodup)
    (hcov : ∀ f ∈ checkedFiles.toList, ∃ a ∈ allAnalyses.toList, a.file = f)
    (hok : validateCheck allAnalyses checkedFiles excludedFiles currentRatchet baseRatchet? none = .ok ()) :
    let shardFiles := selectShardFiles shard checkedFiles
    let shardAnalyses := allAnalyses.filter fun a => shardFiles.contains a.file
    validateShardCheck shardAnalyses checkedFiles excludedFiles currentRatchet baseRatchet? shard = .ok () := by
  intro shardFiles shardAnalyses
  have ⟨hcurOk, hbaseExcl, hAllValid⟩ :=
    (validateCheck_none_ok_iff allAnalyses checkedFiles excludedFiles currentRatchet baseRatchet?).mp hok
  rw [validateShardCheck_ok_iff]
  have hmemShardAna : ∀ a, a ∈ shardAnalyses.toList ↔
      a ∈ allAnalyses.toList ∧ a.file ∈ shardFiles.toList := by
    intro a
    simp [shardAnalyses]
  refine ⟨hnodupChecked, hcurOk, ?_, ?_, ?_, ?_, ?_⟩
  · intro base hEq
    refine ⟨hbaseExcl base hEq, fun f e hcurGet => ?_⟩
    have hfChecked := (hcurOk f e hcurGet).2
    rcases hcov f hfChecked with ⟨a, haMem, haFile⟩
    have ⟨hsync, hmono⟩ := hAllValid a haMem
    rw [haFile, hcurGet] at hsync
    have hma := hmono base hEq
    rw [haFile] at hma
    have hres := checkMonotonicFile_of_exactSync a e base[f]? hsync (by rw [haFile]; exact hma)
    rw [haFile] at hres
    exact hres
  · have hsub : shardAnalyses.toList.Sublist allAnalyses.toList := by
      simp [shardAnalyses]
    exact hnodupAnalyses.sublist (hsub.map (·.file))
  · intro a ha
    exact ((hmemShardAna a).mp ha).2
  · intro f hfSh
    have hfSorted : f ∈ (sortCheckedFiles checkedFiles).toList :=
      (selectShardList_sublist shard.index shard.count 0 (sortCheckedFiles checkedFiles).toList).subset hfSh
    have hfChecked : f ∈ checkedFiles.toList :=
      (sortCheckedFiles_perm checkedFiles).mem_iff.mp hfSorted
    rcases hcov f hfChecked with ⟨a, haMem, haFile⟩
    exact ⟨a, (hmemShardAna a).mpr ⟨haMem, haFile ▸ hfSh⟩, haFile⟩
  · intro a ha
    exact hAllValid a ((hmemShardAna a).mp ha).1

end

end NoComments.RatchetCore
