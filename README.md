# lean-no-comments

[![CI](https://github.com/rbeauchamp/lean-no-comments/actions/workflows/ci.yml/badge.svg)](https://github.com/rbeauchamp/lean-no-comments/actions/workflows/ci.yml) [![Latest Release](https://img.shields.io/github/v/release/rbeauchamp/lean-no-comments)](https://github.com/rbeauchamp/lean-no-comments/releases/latest) [![License: MIT](https://img.shields.io/badge/license-MIT-green)](LICENSE) [![Lean 4](https://img.shields.io/badge/Lean-4-0f172a)](lean-toolchain)

A comment checker for Lean 4 repositories that stops stale, redundant, and excuse comments from piling up while letting existing projects adopt a zero-comment standard on day one. Download a verified prebuilt binary, initialize your baseline in one step, and block new comments automatically while draining older ones at your own pace.

## Overview

Simple text searches trip over comment markers inside strings, while an instant full ban blocks existing repositories from getting started. This tool parses every tracked source file with Lean's real parser and enforces a downward-only comment ratchet backed by a formally proved decision core (see [INTENT.md](INTENT.md) for project intent and governing principles, and the [full specification](SPEC.md) for details):

- **Parser-accurate:** Detects all four Lean comment forms while ignoring strings and literals.
- **Adopt on day one:** Locks your current comment baseline immediately, blocks any pull request that adds comments or weakens the baseline, and lets you remove older comments incrementally.
- **Fast and formally backed:** Runs in parallel across single- or multi-workspace repositories during automated checks, with its scanning, configuration, and ratchet rules proved inside Lean itself.

## Quick Install

Download a pinned release binary (`linux-x86_64` or `darwin-arm64`) and its `.sha256` sidecar from [GitHub Releases](https://github.com/rbeauchamp/lean-no-comments/releases), verify the checksum before making it executable, and install it into `~/.local/bin` (see [SPEC.md](SPEC.md#installation-and-verification) for strict sidecar parsing, `scripts/install.sh` with `--sha256` pinning, SLSA provenance verification, or building from source):

```sh
VERSION="vX.Y.Z"       # pin a release tag from GitHub Releases matching your lean-toolchain
TARGET="darwin-arm64"  # or linux-x86_64
BASE="https://github.com/rbeauchamp/lean-no-comments/releases/download/${VERSION}"

curl -fsSLO --proto '=https' --tlsv1.2 "${BASE}/no-comments-${TARGET}"
curl -fsSLO --proto '=https' --tlsv1.2 "${BASE}/no-comments-${TARGET}.sha256"
shasum -a 256 -c "no-comments-${TARGET}.sha256"  # on Linux: sha256sum --check --strict "no-comments-${TARGET}.sha256"
```

On releases published with SLSA build-provenance attestations, also verify provenance with [`gh attestation verify`](SPEC.md#slsa-build-provenance-verification), then install the verified binary:

```sh
gh attestation verify "no-comments-${TARGET}" \
  --repo rbeauchamp/lean-no-comments \
  --signer-workflow rbeauchamp/lean-no-comments/.github/workflows/release.yml \
  --source-ref "refs/tags/${VERSION}" \
  --hostname github.com \
  --deny-self-hosted-runners

install -d "${HOME}/.local/bin" && install -m 0755 "no-comments-${TARGET}" "${HOME}/.local/bin/no-comments"
```

### Updating

Repeat the pinned download and verification steps above with the new release tag from [GitHub Releases](https://github.com/rbeauchamp/lean-no-comments/releases) (matching your repository's `lean-toolchain`), or run a locally checked-out copy of [`scripts/install.sh`](scripts/install.sh) with `--version` and `--sha256`.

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

- Project intent and Radical Simplicity: [INTENT.md](INTENT.md)
- Full specification, Trusted Computing Base, `.no-comments.json` schema, CLI reference, GitHub Action inputs, 2-PR bootstrap workflow, and source build: [SPEC.md](SPEC.md)
- Companion comment-draining agent skill: [`/delete-comment`](skills/delete-comment/SKILL.md)
- Isolated formal specification and owner confirmation record: [specification/README.md](specification/README.md) · [specification/confirmation.md](specification/confirmation.md)
- Contributing, local verification, agent rules, and documentation ownership: [CONTRIBUTING.md](CONTRIBUTING.md) · [AGENTS.md](AGENTS.md)
- Security policy and code of conduct: [SECURITY.md](SECURITY.md) · [CODE_OF_CONDUCT.md](CODE_OF_CONDUCT.md)
- Licensed under the [MIT License](LICENSE).
