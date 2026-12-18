# lean-no-comments

[![CI](https://github.com/rbeauchamp/lean-no-comments/actions/workflows/ci.yml/badge.svg)](https://github.com/rbeauchamp/lean-no-comments/actions/workflows/ci.yml) [![Latest Release](https://img.shields.io/github/v/release/rbeauchamp/lean-no-comments)](https://github.com/rbeauchamp/lean-no-comments/releases/latest) [![License: MIT](https://img.shields.io/badge/license-MIT-green)](LICENSE) [![Lean 4](https://img.shields.io/badge/Lean-4-0f172a)](lean-toolchain)

A comment checker for Lean 4 repositories that stops stale, redundant, and excuse comments from piling up while letting existing projects adopt a zero-comment standard on day one. Install the binary in one command, initialize your baseline in one step, and block new comments automatically while draining older ones at your own pace.

## Overview

Simple text searches trip over comment markers inside strings, while an instant full ban blocks existing repositories from getting started. This tool parses every tracked source file with Lean's real parser and enforces a downward-only comment ratchet backed by a formally proved decision core (see [project intent](INTENT.md) for mission and governing principles, and the [full specification](SPEC.md) for details):

- **Parser-accurate:** Detects all four Lean comment forms while ignoring strings and literals.
- **Adopt on day one:** Locks your current comment baseline immediately, blocks any pull request that adds comments or weakens the baseline, and lets you remove older comments incrementally.
- **Fast and formally backed:** Runs in parallel across single- or multi-workspace repositories during automated checks, with its scanning, configuration, and ratchet rules proved inside Lean itself.

## Quick Install

Install the SHA-256-verified prebuilt binary (`linux-x86_64` or `darwin-arm64`) with one command (see [SPEC.md](SPEC.md#installation-and-verification) to pin a digest or build from source):

```sh
curl -fsSL https://raw.githubusercontent.com/rbeauchamp/lean-no-comments/main/scripts/install.sh | sh
```

### Updating

Re-run the same installer command above to verify and install the latest release from [GitHub Releases](https://github.com/rbeauchamp/lean-no-comments/releases) (matching your repository's `lean-toolchain`).

## Usage

From the root of a built Lean 4 repository, initialize configuration and baseline in one step, then run the default check on subsequent changes:

```sh
no-comments init
no-comments check
```

In GitHub Actions (with `actions/checkout` `fetch-depth: 0`), run the reusable SHA-256-verified composite action pinned to a release commit SHA:

```yaml
- uses: rbeauchamp/lean-no-comments@<commit-sha> # vX.Y.Z
```

See [SPEC.md](SPEC.md#cli-reference) for the full CLI reference, `.no-comments.json` configuration, sharding, and the 2-PR CI bootstrap lifecycle.

## Learn More & License

- Project intent, mission, and Radical Simplicity: [INTENT.md](INTENT.md)
- Full specification, Trusted Computing Base, `.no-comments.json` schema, CLI reference, GitHub Action inputs, 2-PR bootstrap workflow, and source build: [SPEC.md](SPEC.md)
- Companion comment-draining agent skill: [`/delete-comment`](skills/delete-comment/SKILL.md)
- Isolated formal specification and owner confirmation record: [specification/README.md](specification/README.md) · [specification/confirmation.md](specification/confirmation.md)
- Contributing, local verification, agent rules, and documentation ownership: [CONTRIBUTING.md](CONTRIBUTING.md) · [AGENTS.md](AGENTS.md)
- Security policy and code of conduct: [SECURITY.md](SECURITY.md) · [CODE_OF_CONDUCT.md](CODE_OF_CONDUCT.md)
- Licensed under the [MIT License](LICENSE).
