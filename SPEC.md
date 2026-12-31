# `lean-no-comments` Technical Specification

This specification defines the Trusted Computing Base (TCB), `.no-comments.json` configuration schema, coverage and fail-closed worker-isolation rules, CLI reference, reusable GitHub Action, 2-PR bootstrap workflow, installation and source build, and skill integration for `lean-no-comments` (`leanprover/lean4:v4.37.1`), below [`INTENT.md`](INTENT.md) (which states the project's intent and Radical Simplicity principles). For a plain-English overview and quick verified installation, see [README.md](README.md#overview).

<figure>
<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/assets/comment-ratchet-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="docs/assets/comment-ratchet-light.svg">
    <img alt="How lean-no-comments helps Lean 4 repositories adopt a zero-comment policy incrementally: a downward-only comment ratchet drains legacy comments from a day-1 baseline to zero while blocking new comments in CI, backed by Lean's real parser (ignoring strings and literals), incremental day-1 adoption, and a formally proved decision core." src="docs/assets/comment-ratchet-light.svg" width="680" height="520">
  </picture>
</p>
<figcaption>

*How the downward-only comment ratchet lets existing Lean 4 repositories adopt a zero-comment policy on day one and drain safely to zero without a big-bang rewrite (see [Bootstrap Workflow (2-PR Lifecycle)](#bootstrap-workflow-2-pr-lifecycle) and [Trusted Computing Base (TCB)](#trusted-computing-base-tcb) below).*

</figcaption>
</figure>

## Trusted Computing Base (TCB)

`lean-no-comments` isolates a **pure, linted decision core** (`NoCommentsCore`, claimed by `lakefile.toml`'s `defaultTargets`) from an **unclaimed runtime and elaboration harness** (`NoCommentsCLI` and `NoComments.Main`):

- **Pure, formally verified core (`NoCommentsCore`: `NoComments.Core`, `NoComments.Config`, `NoComments.RatchetCore`):** Zero `IO`, zero `Lake`, zero `partial`, zero `sorry`, audited under `regula` `standard-logical`.
- **Isolated formal specification (`specification/` `NoCommentsSpecification`):** Uses `lean-intent` (opt-in confirmation mode, with human-intent confirmation recorded in [specification/confirmation.md](specification/confirmation.md) and Git history) to prove adequacy, bi-directional blind second-model comparison, end-to-end `Meets` refinement for all 17 pure contracts, typed `Required` theorem coverage, and strict compiled IR reachability from `no-comments` via `LeanIntent.Execution.Read.checkStrict` without adding `lean-intent` dependency weight to the shipped binary (see [specification/README.md](specification/README.md) and [specification/confirmation.md](specification/confirmation.md)).
- **Runtime & elaboration harness (`NoCommentsCLI` and `NoComments.Main`):** Handles filesystem I/O, Git queries, workspace discovery/initialization, Lake workspace loading, and parallel worker processes outside the proved core.

### Formally Verified Across `NoCommentsCore` and `specification/`

Every theorem in `NoComments/Core.lean`, `NoComments/RatchetCore.lean`, and `specification/NoCommentsSpecification/` depends solely on standard logical axioms (`[propext, Classical.choice, Quot.sound]` or subsets thereof), verified under `regula/lint` (`standard-logical`) and `lake exe spec-check`:

- **Trivia and syntax byte-interval completeness:** `scanTrivia_coverage`, `checkSlice_coverage`, `collectSyntax_coverage`, `collectRanges_coverage`, and `sourceOrder_mem_iff` (with `collectRanges_meets` and `sourceOrder_meets` in `NoCommentsSpecification.Refinement.Core`) prove that `scanTrivia` and `collectSyntax` run with total structural/well-founded recursion (zero `partial` functions) and account for **every single byte** in `[0, endPos)` across every command range—either covered by an original syntax leaf passing `checkToken`, a recorded comment span in `CommentAcc.spans`, or scanned whitespace (`ByteAccounted`).
- **Token boundary safety:** `checkToken_ok_iff` and `checkToken_meets` prove a parser token passes `checkToken` if and only if it contains no `--` / `/-` sequence and no `--` / `/-` boundary crossing, parses identically as a literal/identifier, or matches a registered symbol parser.
- **Exact distinct line counting and comment extraction:** `distinctCommentLines_exact`, `distinctCommentLines_unique`, `isFingerprint_meets`, `fingerprint_meets`, `distinctCommentLines_meets`, and `analyzeComments_meets` establish exact cardinality of the sorted duplicate-free line union, 16-char lowercase hex fingerprints, and pure per-file comment summaries.
- **Ratchet sorting, multiset monotonicity, and check validation:** `firstOutOfOrder_eq_none_iff`, `sortFingerprints_count`, `missingFrom_count`, `missingFrom_isEmpty_iff`, `missingFrom_both_isEmpty_iff`, `parseRatchetJson_meets`, `checkExactSync_meets`, `checkMonotonicFile_meets`, and `validateCheck_meets` prove sortedness validation (`Pairwise (· ≤ ·)`), count-preserving sorting, exact multiset subset/equality semantics, pure `Lean.Json` ratchet record decoding, exact sync, and strict downward merge-base monotonicity.
- **Deterministic sharding grammar, partition, and validation equivalence (`NoComments.RatchetCore`):** `parseShardSpec_ok_iff`, `shardSelects_iff`, `shardSelects_existsUnique`, `shardIndices_disjoint`, `shardIndices_union`, `sortCheckedFiles_eq_of_perm`, `selectShardFiles_eq_of_perm`, `selectShardFiles_cover`, `selectShardFiles_disjoint`, `selectShardFiles_sum_sizes`, `validateShardCheck_ok_iff`, `validateShardCheck_all_shards_implies_validateCheck`, and `validateCheck_implies_validateShardCheck` prove strict decimal `<s/K>` parsing (`1 ≤ K ≤ 1024`, `0 ≤ s < K`, no leading zeros or whitespace), order-independent lexicographic partitioning into `K` pairwise-disjoint shards covering every checked file, fail-closed 1-to-1 shard analysis and global ratchet validation, and sound/complete equivalence between passing all `K` shards and unsharded `validateCheck`.
- **Configuration record decoding and exhaustive unambiguous classification:** `parseConfigJson_meets`, `classifyFile_meets`, and `classifyTrackedFiles_meets` prove strict pure `Lean.Json` `.no-comments.json` record decoding/normalization/schema validation and fail-closed classification where every tracked file matches at most one `exclude` prefix and (when unexcluded) exactly one workspace.

### Unproved Harness TCB (`NoCommentsCLI` and External Boundaries)

- **Unproved `NoCommentsCLI` and binary modules (`NoComments.ConfigIO`, `NoComments.Init`, `NoComments.Ratchet`, `NoComments.Runner`, `NoComments.LakeEnv`, `NoComments.Worker`, `NoComments.TestListing`, and `NoComments.Main`):** Filesystem reads/writes, `no-comments init` Lake workspace auto-discovery and config/ratchet file creation ahead of the proved pure validators, raw JSON parsing via `Lean.Json.parse` (`NoComments.ConfigIO.loadConfig`, `NoComments.Ratchet.loadCurrentRatchet`, and `NoComments.Ratchet.resolveBaseRatchet`) ahead of the proved pure `Lean.Json` decoders (`NoComments.Config.parseConfigJson` and `NoComments.RatchetCore.parseRatchetJson`), subprocess execution, CLI flag parsing and `--shard` target dispatch (with multi-job CI responsible for running and requiring all `K` shards `0/K`..`(K-1)/K` against the same commit), multi-worker IPC, `lakefile.toml` / workspace discovery, structural `.olean` `parserExtension`-transparency scanning (`--scan-oleans`) and closed syntax-inert command skipping with fail-closed fallback to full elaboration, and the persistent-worker isolation boundary (files scheduled onto the same bounded persistent worker within an identical runtime environment share an OS process and assume elaborated commands and imported plugins/initializers do not depend on per-file isolation of process-global mutable state such as imported `IO.Ref`s, native plugin globals, or OS environment mutations).
- **Installer and CI wrapper scripts (`scripts/install.sh`, `scripts/release-checksums.txt`, and `action.yml`):** Release-tag resolution, HTTPS download (`curl`), SHA-256 sidecar/digest verification (`awk`, `sha256sum`/`shasum`), optional `origin/<branch>` ref fetching, CLI argument dispatch, and `require-zero` inventory-summary matching (`tail`, `grep`) outside the Lean binary.
- **Lean `v4.37.1` runtime and parser/elaboration internals:** Dynamic library loader (`Lean.loadDynlib`, `Lean.loadPlugin`), opaque `Lean.Json.parse` / `Json.Parser.anyCore`, `Lean.readModuleData` / `Lean.readModuleDataParts`, `Lean.Parser.parseHeader`, `Lean.importModulesCore` / `Lean.finalizeImport` / `Lean.getRegularInitAttrModIdxs`, `Elab.checkDeprecatedImports`, `Elab.checkModuleNamePortability`, `Elab.Frontend.elabCommandAtFrontend`, `Elab.derivingHandlersRef`, and `Parser.parseCommand` / `Parser.parserExtension` / `Parser.tokenFn` / `Parser.interpolatedStrFn` / `Parser.symbolFn`.
- **Lake and toolchain checks:** Workspace/environment evaluation (`lake env`, `Lake.loadWorkspace`, `Lake.setupServerModule`, `Lake.dirExt`, `lake setup-file --no-build`) and toolchain version checks (`lean --version` version + commit hash).
- **Git and operating-system behavior:** Git invocation (`git ls-files --full-name -z -- '*.lean'`, `git ls-files --full-name -z -- lakefile.toml lakefile.lean '*/lakefile.toml' '*/lakefile.lean'`, `git merge-base`, `git ls-tree`, `git show`) and operating-system filesystem behavior.

## Configuration: `.no-comments.json`

Run `no-comments init` to generate `.no-comments.json` automatically for single- or multi-workspace repositories, or edit `.no-comments.json` at the repository root to add `exclude` rules, custom `srcDir`, `lakeArgs`, or `toolPrefixes`:

```json
{
  "workspaces": [
    {
      "dir": ".",
      "srcDir": ".",
      "lakeArgs": [],
      "toolPrefixes": ["tools/"],
      "excludePrefixes": ["specification/"]
    },
    {
      "dir": "specification",
      "srcDir": "src",
      "lakeArgs": ["-f", "lakefile.toml"],
      "toolPrefixes": [],
      "excludePrefixes": []
    }
  ],
  "exclude": [
    {
      "prefix": "docs/LiterateGuide.lean",
      "reason": "Literate Verso prose document"
    },
    {
      "prefix": "docs/LiterateGuide/",
      "reason": "Literate Verso documentation sections"
    }
  ],
  "ratchet": "tools/comment-ratchet.json"
}
```

### Coverage & Fail-Closed Rules

- **Exhaustive, unambiguous file coverage:** Every tracked `.lean` file returned by `git ls-files --full-name -z -- '*.lean'` must match **at most one** top-level `exclude` rule and, if unexcluded, **exactly one** workspace in `workspaces` (respecting workspace-relative `excludePrefixes`). Any unowned or doubly owned file fails closed.
- **`dir` and `ratchet`:** Repository-relative paths. Top-level `exclude[].prefix` is also repository-relative; `srcDir`, `toolPrefixes`, and `excludePrefixes` inside a workspace are relative to `workspaces[i].dir`. Trailing `/` matches directory trees (`tools/` matches `tools/Check.lean`); paths without `/` match exact files or subtrees (`lakefile.lean` matches only `lakefile.lean`; `docs` matches `docs` or `docs/...`).
- **Toolchain lock:** Before inspecting any workspace, `no-comments` runs `lean` (`lean [<+toolchain>] --version`, forwarding any leading Elan `+toolchain` selector from `lakeArgs`) in that workspace and then verifies `<LEAN_SYSROOT>/bin/lean --version` returned by Lake, failing closed if `LEAN_SYSROOT` is empty or either the Lean version or commit githash disagrees with the compiled binary.
- **Native worker isolation — workspace preparation:** Each active workspace is prepared in parallel up to `--jobs` across distinct resolved TOML Lake workspaces that meet all of: no `-f`/`--file` or `--packages`, no `lakefile.lean`, default `lakefile.toml` and `lake-manifest.json` storage paths, non-`lakefile.lean` local path dependencies, and verified isolated `.lake` storage; workspaces sharing a Lake root or whose storage disjointness cannot be established are serialized.
- **Native worker isolation — single `lake <lakeArgs> env` pass & `Lake.dirExt`:** Captures workspace paths once per active workspace using `--print-env` and `prepareToolImports` directly for tool-only invocations, or `Lake.loadWorkspace` (`mod.setup.fetch` with `mod.serverOptions`, `mod.header.fetch`, `Lake.setupServerModule`, and `Lake.realConfigFile` for `lakefile.lean`, falling back to `lake setup-file --no-build` and `prepareToolImports` for `toolPrefixes` scripts) whenever non-tool targets are present, propagating Lake's resolved package directory into `Lake.dirExt` in compiled workers for the active configuration file across batch, `toolPrefixes`, and fallback targets (leaving non-configuration modules named `lakefile` unset) so `Lake.DSL.__dir__` resolves identically to Lake while staged `lean --run` runners remain free of `Lake` imports.
- **Native worker isolation — `.olean` `parserExtension`-transparency bucketing, bounded persistent worker pool & prefix caching:** For multi-file runs, a short-lived `--scan-oleans` subprocess inspects each workspace's `.olean`/`.olean.server`/`.olean.private`/`.ir` artifacts structurally via `Lean.readModuleData` / `Lean.readModuleDataParts` (never by module-name lists, using effective `inServer := !isModule || inServer` matching `Lean.importModulesCore`'s `globalLevel ≥ .server`), classifying a module as parser-transparent only when Lean's `Lean.namespacesExt` extension name resolves uniquely, the module loads cleanly, matches the target's module-system compatibility, has zero non-empty entries in `parserExtension`, `aliasExtension`, `regularInitAttr`, `builtinInitAttr`, `macroAttribute`, `commandElabAttribute`, `inductiveElabAttr`, `termElabAttribute`, `doElemElabAttribute`, `controlInfoElemAttribute`, `precheckAttribute`, `tacticElabAttribute`, `grindTacElabAttribute`, `tryTacticElabAttribute`, `symSimprocElabAttribute`, `symDischargerElabAttribute`, `symDSimprocElabAttribute`, `trySuggestionExtension`, `simprocExtension`, `simprocSEvalExtension`, `simprocDeclExt`, `cbvSimprocExtension`, `cbvSimprocDeclExt`, `frameProcExt`, `librarySuggestionsExt`, `passManagerExt`, or `ConstantFold.folderExt`, and declares no `Parser`/`TrailingParser`/`ParserDescr`/`TrailingParserDescr`, `Lean.Syntax`, or `autoParam`-mentioning constants. Transparent modules (up to a bounded expansion fanout so barrel modules are not exploded) are expanded through the exact `Lean.importModulesCore` module-system lattice, transitively dominated frontier imports are pruned via exact reachability bitsets, truly omitted namespaces are extracted directly from `Lean.namespacesExt` over modules not loaded by the pruned frontier (via an exact `importModulesCore` BFS for `module` targets), and remaining syntax-effective imports are ordered frequency-descending (breaking ties by module name) to group targets into shared syntax buckets and cache shared and adjacent-group longest-common-prefix `Lean.ImportState` snapshots across distinct buckets. Each persistent worker loads required `dynlibs` / `plugins` once via `Lean.loadDynlib` / `Lean.loadPlugin`, binds permanently to its `ProcessRuntimeKey` (separating permanent process binding, prefix snapshots, and `runtimeOnlyMods` tracking from optional `LastEnvCache` so even caught fast-path import errors never downgrade a bound worker, drop `runtimeOnlyMods`, or reload dynlibs/plugins, and failing closed on runtime mismatch), reuses its exact loaded base `Environment` (verified per loaded module against `ImportArtifacts`) on consecutive identical-bucket files, fails closed to a fresh worker retry before running initializers if a previously `.runtime`-only module with `[init]` entries is subsequently needed with runtime initialization enabled (`Lean.getRegularInitAttrModIdxs`), resolves each target's real filesystem path in the worker for both `--worker-loop` and single-shot `--worker` modes and passes it to `Lean.Parser.mkInputContext` (so relative `include_str` paths resolve against the file's real directory while diagnostic locations and inventory, check, and ratchet reports retain canonical repository-relative paths), and recycles workers cleanly across incompatible heavy closures or bounded private relocated-region / distinct-environment ceilings.
- **Native worker isolation — closed syntax-inert command fast path, fail-closed fallback & shared-process boundary:** Each file reuses the imported base `Environment` before `setMainModule` / `setModulePackage` with a fresh `Command.State`, restored workspace working directory (`IO.Process.setCurrentDir`), reset heartbeat counter, and loop-scoped Lean `stdin` isolation plus fail-closed `stdout` capture (refusing any unexpected stdout bytes emitted during elaboration), and parses every command through `Lean.Parser.parseCommand` before passing all contiguous `CommandRange`s to the untouched `NoComments.Core.collectRanges`. On non-`lakefile.lean` targets with zero active plugins (after stripping `libLake_shared` on non-dynlib targets) where runtime checks confirm zero non-builtin global or `scopedEntries` `macroAttribute` / `commandElabAttribute` hooks on all 14 fast-pathed command kinds (`declaration`, `in`, `variable`, `include`, `omit`, `moduleDoc`, `open`, `set_option`, `universe`, `namespace`, `section`, `end`, `eoi`, `exit`), zero non-sysroot `LCNF.passManagerExt` compiler passes, `ConstantFold.folderExt` constant folders, or `Lean.Syntax`/`autoParam` constants, and zero non-sysroot global or `scopedEntries` hooks on any core syntax kind across `termElabAttribute`, `inductiveElabAttr`, `doElemElabAttribute`, `controlInfoElemAttribute`, `precheckAttribute`, `tacticElabAttribute`, `grindTacElabAttribute`, `tryTacticElabAttribute`, `symSimprocElabAttribute`, `symDischargerElabAttribute`, `symDSimprocElabAttribute`, and `macroAttribute` (plus `ident`/`choice`/`null` macros), the worker skips `Lean.Elab.Frontend.elabCommandAtFrontend` only for a closed, source-verified set of syntax-inert commands (`Lean.Parser.Command.declaration` with closed Lean builtin non-parser attributes whose priority/argument syntax is also macro-checked and with `@[ext]` and core-macro-hooked attributes gated on zero custom simproc/`try_suggestion`/`frameproc`/`library_suggestions` hooks, unique `Lean.ResolveName.resolveGlobalName`-verified single-handler `builtin_initialize` deriving classes excluding `TypeName` when no custom simproc/`try_suggestion`/`frameproc`/`library_suggestions` hook is active, dotted-name `expandNamespacedDeclaration` namespace-activation and `currNamespace`-shift checks, and an AST/pure-`MacroM` scan rejecting `Lean.Parser.Command.versoCommentBody`, `Lean.Parser.Command.contractDeclVal`, `Lean.Parser.Command.computedFields`, syntax quotations/dynamic quotations under incomplete environments, and—outside `debug.byAsSorry`-skipped `theorem ... := by ...` proofs—`autoParam` identifiers, `Lean.byElab`, `Lean.includeStr`, `Lean.Parser.Tactic.runTac`, any non-sysroot global or scoped term/inductive/do/controlInfo/precheck/tactic/grind/try/sym* elaborator, (whenever a non-sysroot `.importedEntries` entry is present in `trySuggestionExtension`/`Simp.simprocExtensionMapRef`/`simprocDeclExt`/`Cbv.cbvSimprocExtension`/`cbvSimprocDeclExt`/`VCGen.frameProcExt`/`LibrarySuggestions.librarySuggestionsExt`) tactic blocks (`by`/`by'`/`binderTactic`/`monotonicityBy`/`tacticSeq*`/`by?`), `Term`/`Tactic.set_option`, and `!debug.byAsSorry`, plus any non-core macro (or core macro under those tactic/simproc hooks) whose pure `MacroM` expansion is scoped, environment-dependent under an incomplete environment, ambiguous, exceeds depth 64, fails, or produces rejected syntax; plain markdown `moduleDoc`; syntax-checked `variable` and `omit`; `include`; and validated `in` wrappers threading live `openDecls` and option values), elaborates `namespace`/`section`/`end`/`set_option`/`universe` directly, tracks namespaces and declaration prefixes introduced by skipped local declarations, checks every standalone `open` for relative shadowing, ambiguity, and live `scopedEntries` prefixes before elaborating/activating or applying reduced opens, and checks every `Command.«in»`, `Term.«open»`, and `Tactic.«open»` for relative shadowing, alias resolution, ambiguity, live `scopedEntries` prefixes, and `scopedHookNamespaces` activation; any parse error, shadowing/unverified `open`, unknown/type-mismatched option, matched custom term/tactic/simproc/macro hook, or non-inert command (such as `syntax`, `macro`, `notation`, `elab`, `attribute`, `initialize`, `mutual`, `#*`, or custom DSL commands) immediately triggers a fail-closed `fallbackFull` pass that re-runs the file under unmodified full imports and full `elabCommandAtFrontend` (overriding **only** `Elab.async := false`, `debug.byAsSorry := true`, `debug.skipKernelTC := true`, `warn.sorry := false`, `warningAsError := false`, and `linter.all := false`). Because batches sharing an identical runtime environment may run in one bounded persistent OS process with its loaded module initializers/plugins, persistent worker reuse assumes elaborated commands and imported plugins do not rely on per-file isolation of process-global mutable state (`IO.Ref`s, native plugin globals, or OS environment mutations).

## CLI Reference

| Command | Purpose | Key Flags |
| :--- | :--- | :--- |
| `no-comments init` | Auto-discover Lake workspaces, write `.no-comments.json` and initial ratchet, and verify with bootstrap check | `--ratchet <path>`, `--force`, `--base-ref <ref>`, `--repo <dir>`, `--config <path>`, `--jobs <n>` |
| `no-comments inventory` | Audit tracked `.lean` files or emit canonical ratchet JSON | `[<file>]`, `--file <file>`, `--json`, `--repo <dir>`, `--config <path>`, `--jobs <n>` |
| `no-comments check` | Enforce exact ratchet sync and merge-base monotonicity | `[--file <file>]`, `--shard <s/K>`, `--base-ref <ref>`, `--bootstrap`, `--repo <dir>`, `--config <path>`, `--jobs <n>` |
| `no-comments --version` / `--help` | Print binary version + compiled Lean version or CLI usage | `--version` (`-V`), `--help` (`-h`) |

```text
no-comments init [--ratchet <path>] [--force] [--base-ref <ref>] [--repo <dir>] [--config <path>] [--jobs <n>]
no-comments inventory [<file>] [--file <file>] [--json] [--repo <dir>] [--config <path>] [--jobs <n>]
no-comments check [--file <file>] [--base-ref <ref>] [--bootstrap] [--repo <dir>] [--config <path>] [--jobs <n>]
no-comments check --shard <s/K> [--base-ref <ref>] [--repo <dir>] [--config <path>] [--jobs <n>]
no-comments [--version | --help]
```

### Subcommands & Flags

- `init`: Discovers Git-tracked Lake workspaces (`lakefile.toml` / `lakefile.lean`, plus an untracked regular root lakefile if present), wires minimal `excludePrefixes` for nested workspaces, validates exhaustive file coverage and live baseline scan in memory before writing `.no-comments.json` (or `--config <path>`) and `comment-ratchet.json` (or `--ratchet <path>`), and reloads and verifies the persisted files pass `check --bootstrap`. Refuses to overwrite existing regular files unless `--force` is passed, and always refuses symlinks or non-regular targets, symlinked or non-directory parent paths, `..` traversal segments, and colliding config/ratchet paths.
- `inventory [<file>]`: Audits all checked files (or one target file) and prints per-file counts and repository totals. Pass `--json` to emit the canonical sorted ratchet JSON (`[]` when zero comments remain).
- `check`: Verifies (1) exact sync between live Lean comments and the checked-in ratchet file, and (2) strict monotonicity (`missingFrom live base` empty and `liveLines ≤ baseLines` per file) against the ratchet at `git merge-base HEAD <base-ref>`. Fails closed whenever `merge-base` cannot be computed or `<base-ref>` does not exist.
- `--ratchet <path>` / `--ratchet=<path>`: Repository-relative ratchet file path written by `init` (defaults to `comment-ratchet.json`). Supported only with `init`.
- `--force`: Permits `init` to overwrite existing regular config/ratchet files. Supported only with `init`.
- `--base-ref <ref>`: Target branch/commit for `merge-base` on `check` or `init` (defaults to `origin/main` when present, otherwise `main`). Never silently masks a broken `origin/main` merge-base with `main`.
- `--bootstrap`: Admits a missing `<ratchet>` file at the computed merge-base **only** when the merge-base commit is reachable and genuinely lacks `<ratchet>`. If `<ratchet>` already exists at the merge-base, `--bootstrap` still enforces full monotonicity against it.
- `--file <file>`: Targets a single tracked file for fast iterative `inventory` or `check` runs (while still validating repository config coverage and ratchets).
- `--shard <s/K>` / `--shard=<s/K>`: Deterministic fail-closed sharding for `check` (`s` and `K` strict non-negative decimals with no whitespace or leading zeros except `"0"`, `1 ≤ K ≤ 1024`, `0 ≤ s < K`). Lexicographically sorts all checked files, checks exact sync and merge-base monotonicity for every file at index `idx` with `idx % K == s`, enforces a fail-closed 1-to-1 match between worker analyses and the shard's file list, and still runs global repository coverage, excluded/unknown ratchet checks, and global ratchet non-regression against merge-base on every shard. Emits the distinct status line `ok: shard s/K: <shardCount>/<totalChecked> file(s) checked (<excluded> excluded), <comments> comment(s), <lines> line(s), merge-base <shortSha>` so a single shard can never masquerade as a full unsharded pass. Fails closed on duplicate `--shard` and cannot be combined with `init`, `inventory`, `--file`, or `--bootstrap`; CI must run and require all `K` shards (`0/K` through `(K-1)/K`) on the same commit for full-repo coverage.
- `--jobs <n>` / `-j <n>`: Number of concurrent worker processes (defaults to `min(cpus, 8)`).
- `--repo <dir>` / `--config <path>`: Run against a specified Git repository root or explicit configuration file path.

## Reusable GitHub Action (`action.yml`)

Pin `rbeauchamp/lean-no-comments` to a full 40-hex commit SHA after `actions/checkout` (`fetch-depth: 0`) and your workspace build:

```yaml
- name: Enforce zero Lean comments
  uses: rbeauchamp/lean-no-comments@<commit-sha> # vX.Y.Z
  with:
    require-zero: 'true'
```

Supported inputs:

- `version`: Release tag (e.g. `v0.5.0`); when omitted, derived automatically from the action checkout's `NoComments/Main.lean` `toolVersion`.
- `sha256-linux-x86_64` / `sha256-darwin-arm64`: Optional 64-hex lowercase SHA-256 digest overrides for supported `linux-x86_64` and `darwin-arm64` runners. When omitted, `action.yml` checks `scripts/release-checksums.txt` for an exact `(version, asset)` match and otherwise downloads and validates the single-line `no-comments-<target>.sha256` release sidecar before `chmod 0755`.
- `base-ref` (default `origin/main`), `fetch-base-ref` (default `true`, fetches `origin/<branch>` when `base-ref` starts with `origin/` and is missing locally), `repo` (default `.`), `config`, `shard`, `jobs`, `bootstrap` (default `false`), and `require-zero` (default `false`; cannot be combined with `shard`, and asserts `no-comments inventory` reports `0/<N> files with comments, 0 comment(s), 0 line(s)` with optional `(<M> excluded)` suffix).

## Bootstrap Workflow (2-PR Lifecycle)

1. **PR 1 (Adoption + Baseline Freeze):**
   - Build affected Lake workspaces (`lake build`).
   - Run `no-comments init` (or edit `.no-comments.json` to add any `exclude` rules / `toolPrefixes` and re-run `no-comments inventory --json > comment-ratchet.json`).
   - Add the composite GitHub Action step with `actions/checkout` (`fetch-depth: 0`) and `bootstrap: 'true'` (or run `no-comments check --bootstrap --base-ref origin/main`).
2. **PR 2+ (Strict Ratchet Enforcement & Drain-Down):**
   - Drop `bootstrap: 'true'` / `--bootstrap` in CI so missing ratchets at merge-base always fail closed.
   - Whenever deleting or migrating comments using [`/delete-comment`](skills/delete-comment/SKILL.md), regenerate the ratchet (`no-comments inventory --json > <ratchet>`) and verify `no-comments check` passes before pushing.

## Installation and Verification

### Pinned Installer & Manual SHA-256 Verification

[`scripts/install.sh`](scripts/install.sh) installs the latest release binary to `~/.local/bin/no-comments` (or `--bin-dir` / `NO_COMMENTS_BIN_DIR`, required if `HOME` is unset) with strict single-line `.sha256` sidecar validation before `chmod 0755`, refusing symlinks or non-regular targets and replacing the destination atomically. To pin an explicit release tag, destination directory, or out-of-band 64-hex SHA-256 digest via CLI flags (or `NO_COMMENTS_VERSION`, `NO_COMMENTS_BIN_DIR`, and `NO_COMMENTS_SHA256`, which flags override):

```sh
./scripts/install.sh --version vX.Y.Z --sha256 <64-hex-sha256> --bin-dir ~/.local/bin
```

To download and verify a release binary (`linux-x86_64` or `darwin-arm64`) manually without running `scripts/install.sh`, copy the tag from the [latest GitHub Release](https://github.com/rbeauchamp/lean-no-comments/releases/latest) (all releases are listed on [GitHub Releases](https://github.com/rbeauchamp/lean-no-comments/releases)):

```bash
TARGET="linux-x86_64" # or darwin-arm64
VERSION="<latest-release-tag>" # e.g. vX.Y.Z from https://github.com/rbeauchamp/lean-no-comments/releases/latest
BASE_URL="https://github.com/rbeauchamp/lean-no-comments/releases/download/${VERSION}"

curl -fsSLO --proto '=https' --tlsv1.2 "${BASE_URL}/no-comments-${TARGET}" &&
curl -fsSLO --proto '=https' --tlsv1.2 "${BASE_URL}/no-comments-${TARGET}.sha256" &&
SUM_LINE="$(LC_ALL=C awk -v f="no-comments-${TARGET}" '
  NR == 1 && length($0) == 66 + length(f) && substr($0, 65) == "  " f && substr($0, 1, 64) ~ /^[0-9a-f]+$/ { line = $0; next }
  { bad = 1 }
  END { if (NR != 1 || bad) exit 1; print line }
' "no-comments-${TARGET}.sha256")" &&
if command -v sha256sum >/dev/null 2>&1; then
  printf '%s\n' "${SUM_LINE}" | sha256sum --check --strict -
else
  printf '%s\n' "${SUM_LINE}" | shasum -a 256 -c -
fi &&
chmod +x "no-comments-${TARGET}" &&
./"no-comments-${TARGET}" --version
```

### SLSA Build-Provenance Verification

Releases built with the attested release workflow emit SLSA build provenance via `actions/attest-build-provenance` for each shipped binary and `.sha256` sidecar. Verify provenance against the exact release tag and GitHub-hosted release workflow before installing:

```sh
gh attestation verify "no-comments-${TARGET}" \
  --repo rbeauchamp/lean-no-comments \
  --signer-workflow rbeauchamp/lean-no-comments/.github/workflows/release.yml \
  --source-ref "refs/tags/${VERSION}" \
  --hostname github.com \
  --deny-self-hosted-runners
```

### Build from Source

Requires Lean matching [`lean-toolchain`](lean-toolchain) (`leanprover/lean4:v4.37.1`):

```bash
git clone https://github.com/rbeauchamp/lean-no-comments.git
cd lean-no-comments
lake build --wfail
env -u REGULA_FULL lake lint
lake build --wfail NoCommentsCLI
lake build --wfail no-comments
(cd specification && lake build --wfail && env -u REGULA_FULL lake lint && lake build spec-check --wfail && lake exe spec-check)
./.lake/build/bin/no-comments check
```

Contributor pull-request verification additionally checks `scripts/install.sh`, `./.lake/build/bin/no-comments inventory`, and `NoComments/TestListing.lean --check`; see [CONTRIBUTING.md#local-verification](CONTRIBUTING.md#local-verification).

## Skill Integration

Copy or link [`skills/delete-comment/`](skills/delete-comment/) (`SKILL.md`) into your project or global skills directory so `/delete-comment` automatically discovers `.no-comments.json`, applies the four-category comment audit, migrates true decision records into project documentation, and drains the ratchet cleanly.

## Acknowledgments

Special thanks to [Matt Pocock](https://github.com/mattpocock), whose [November 20, 2026 post](https://x.com/mattpocockuk/status/2123798388227403983) inspired this tool and workflow. His framing—classifying every comment as a tautology, excuse, stale note, or real decision record, then pairing automated comment-ban enforcement with a repeatable refactoring pass—shaped both `no-comments`'s ratcheted zero-growth design and the companion [`/delete-comment`](skills/delete-comment/SKILL.md) skill.
