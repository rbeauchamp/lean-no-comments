# Agent Instructions (`lean-no-comments`)

This repository (`rbeauchamp/lean-no-comments`) is **public** and self-contained for all engineering rules governing it; it does not depend on external user-level instructions. Read [INTENT.md](INTENT.md), [CONTRIBUTING.md](CONTRIBUTING.md), [SPEC.md](SPEC.md), and [README.md](README.md) in full before modifying code, proofs, or documentation.

## Standalone Deductive and Formal Engineering Rules

- **Methodology:** Follow [INTENT.md#radical-simplicity](INTENT.md#radical-simplicity) and [CONTRIBUTING.md#deductive-and-formal-engineering-standards](CONTRIBUTING.md#deductive-and-formal-engineering-standards) — Radical Simplicity, the 5-rung enforcement ladder and cost bound, design-and-attack-first, guard-removal caller-route derivation (a wrong result under exit `0` is never cheap or exempt), proof-to-execution linkage and proof economy, and 3-part defect closure.
- **Evidence honesty and attribution:** Distinguish machine-checked, argued from source, observed, assumed, and open claims; read every affected module and relevant source in full, report any unreadable source immediately rather than guessing, never fabricate owner quotes or attribution, and keep owner-confirmed commitments distinct from delegated agent decisions.
- **Review cost bound and convergence:** Fix every finding whose failure is serious, hard to undo, or observed; record cheap/unobserved static remainders as accepted risk with reason. Cap validation review loops at 3 rounds and triage remaining findings under the cost bound rather than looping indefinitely.

## Architecture, Policy, and Verification

- **Architecture and TCB split:** Keep pure, linted `NoCommentsCore` separate from the unproved `NoCommentsCLI` harness (`NoComments.ConfigIO`, `NoComments.Init`, `NoComments.Ratchet`, `NoComments.Runner`, `NoComments.LakeEnv`, `NoComments.Worker`, `NoComments.TestListing`, `NoComments.Main`) and the isolated `specification/` sub-package (`NoCommentsSpecification` and `spec-check`) per [SPEC.md#trusted-computing-base-tcb](SPEC.md#trusted-computing-base-tcb) and [CONTRIBUTING.md#architecture--purity-rules](CONTRIBUTING.md#architecture--purity-rules).
- **Repository invariants:** Enforce `0` Lean comments (`comment-ratchet.json` `[]`), strict `NoCommentsCore` purity (`module`, `warningAsError = true`, `regula/lint` `standard-logical`), and `tests_as_evidence: forbid` (zero test files or test commands; verification rests on kernel proofs and clean execution) per [CONTRIBUTING.md#architecture--purity-rules](CONTRIBUTING.md#architecture--purity-rules).
- **Required local checks:** Run the full script check, build, `regula` lint, `specification/` `spec-check`, `no-comments inventory`/`check`, and `NoComments/TestListing.lean --check` sequence in [CONTRIBUTING.md#local-verification](CONTRIBUTING.md#local-verification) before committing or opening a pull request.
- **Commits, pull requests, and public hygiene:** Follow [CONTRIBUTING.md#pull-requests--commits](CONTRIBUTING.md#pull-requests--commits) (GPG-signed Conventional Commits, all four headings of [`.github/pull_request_template.md`](.github/pull_request_template.md), single-line Markdown/GitHub prose, zero AI co-author lines, and zero private repository, internal tool, internal coordination, or local path references).

## In a Cloud Session (Without Local Validation Gate)

When working in a cloud environment that cannot run the local validation pipeline:

1. **Independent adversarial review:** Have an agent that did not author the change review the diff and PR description (attacking every claim in the description) before marking the PR ready or merging, and re-review after any subsequent edit.
2. **Clean local checks and CI:** Run all commands under [CONTRIBUTING.md#local-verification](CONTRIBUTING.md#local-verification) from a clean checkout without `.lake`, and confirm all GitHub Actions checks pass on the exact head commit standing on current `main` (re-running every check after any new push).
3. **Accepted risk accounting:** Record under `# Accepted risk` in the PR description that the local validation gate did not run, naming the exact commit checked, verbatim command results, the CI workflow run, who reviewed, and anything left unchecked.
