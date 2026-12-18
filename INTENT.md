# `lean-no-comments` — Project Intent

Owner intent, mission, and governing simplicity principles for `rbeauchamp/lean-no-comments`. See [`README.md`](README.md) for the plain-English overview and quick install, [`SPEC.md`](SPEC.md) for the technical specification and Trusted Computing Base, [`specification/README.md`](specification/README.md) for the isolated formal specification, [`specification/confirmation.md`](specification/confirmation.md) for the owner's confirmation record, and [`CONTRIBUTING.md`](CONTRIBUTING.md) and [`AGENTS.md`](AGENTS.md) for contributor, purity, and verification rules.

## Mission

Comments in Lean 4 codebases tend to drift into three failure modes: restating what the type or proof already expresses, apologizing for weak abstractions instead of fixing them, or drifting out of sync while code and theorems evolve. Rather than waiting for a massive rewrite day, `no-comments` locks the baseline in place immediately—freezing total comments and distinct comment lines across every tracked `.lean` file—and pairs that enforcement with the repeatable [`/delete-comment`](skills/delete-comment/SKILL.md) skill to drive legacy comment counts monotonically toward zero.

## Radical Simplicity

An API, specification, proof, or implementation is not complete merely because it works; it is complete only when nothing left can be removed without losing required capability, clarity, or guarantees.

- **Single authoritative mechanism:** Every behavioral decision, policy boundary, contract, and persistence record has one authoritative owner and code path—no parallel control planes, overlapping mode flags, duplicate concepts, or redundant extension layers.
- **Deterministic boundaries over prose guesswork:** Whenever the system already observes the state needed to pause, refuse, or advance, enforce that boundary in types, proofs, or code rather than shipping ambiguous knobs backed by written warnings.
- **Subtraction over layering:** When a simpler mechanism replaces an older one, delete the superseded code, flag, workaround, or fallback path in the same change. Any unavoidable external compatibility or migration bridge (honoring SemVer on public interfaces) must state an explicit retirement date and measurable exit trigger.
- **Minimal justified surface area:** Every public interface, command, flag, configuration key, abstraction, and document must earn its ongoing cognitive, verification, and failure-mode cost against the simplest sound alternative.
- **Non-weakening boundaries:** Radical simplicity is never literal code-golfing and never removes guarantees. Independent checks separated by a trust boundary (such as author vs. independent checker, local gate vs. clean-room CI, or formal proof vs. independent blind reading), fail-closed security/custody guards, formal proofs, and structures required by measured operational constraints are essential, not duplication. Prefer unentangled clarity over clever compression, and avoid gratuitous churn on already-clean working code.
