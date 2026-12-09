#!/bin/sh
set -eu

REPO="rbeauchamp/lean-no-comments"
VERSION="${NO_COMMENTS_VERSION:-}"
BIN_DIR="${NO_COMMENTS_BIN_DIR:-}"
PINNED_SHA256="${NO_COMMENTS_SHA256:-}"

usage() {
  cat <<'EOF'
Usage: install.sh [--version <vX.Y.Z>] [--bin-dir <dir>] [--sha256 <64-hex>] [--help]

Downloads a SHA-256-verified prebuilt `no-comments` release binary for
linux-x86_64 or darwin-arm64 and installs it to <dir>/no-comments
(default: ~/.local/bin/no-comments).
EOF
}

while [ "$#" -gt 0 ]; do
  case "$1" in
    --help|-h)
      usage
      exit 0
      ;;
    --version)
      if [ "$#" -lt 2 ] || [ -z "$2" ]; then
        echo "error: --version requires a release tag (e.g. v0.5.0)" >&2
        exit 1
      fi
      VERSION="$2"
      shift 2
      ;;
    --version=*)
      VERSION="${1#--version=}"
      if [ -z "$VERSION" ]; then
        echo "error: --version requires a release tag (e.g. v0.5.0)" >&2
        exit 1
      fi
      shift
      ;;
    --bin-dir)
      if [ "$#" -lt 2 ] || [ -z "$2" ]; then
        echo "error: --bin-dir requires a directory path" >&2
        exit 1
      fi
      BIN_DIR="$2"
      shift 2
      ;;
    --bin-dir=*)
      BIN_DIR="${1#--bin-dir=}"
      if [ -z "$BIN_DIR" ]; then
        echo "error: --bin-dir requires a directory path" >&2
        exit 1
      fi
      shift
      ;;
    --sha256)
      if [ "$#" -lt 2 ] || [ -z "$2" ]; then
        echo "error: --sha256 requires a 64-character lowercase hex digest" >&2
        exit 1
      fi
      PINNED_SHA256="$2"
      shift 2
      ;;
    --sha256=*)
      PINNED_SHA256="${1#--sha256=}"
      if [ -z "$PINNED_SHA256" ]; then
        echo "error: --sha256 requires a 64-character lowercase hex digest" >&2
        exit 1
      fi
      shift
      ;;
    *)
      echo "error: unknown argument '$1'" >&2
      usage >&2
      exit 1
      ;;
  esac
done

if [ -z "$BIN_DIR" ]; then
  if [ -z "${HOME:-}" ]; then
    echo "error: HOME is unset; pass --bin-dir <dir> or set NO_COMMENTS_BIN_DIR" >&2
    exit 1
  fi
  BIN_DIR="${HOME}/.local/bin"
fi

if ! command -v curl >/dev/null 2>&1; then
  echo "error: curl is required to download release binaries" >&2
  exit 1
fi

OS="$(uname -s)"
ARCH="$(uname -m)"
case "${OS}:${ARCH}" in
  Linux:x86_64)
    TARGET="linux-x86_64"
    ;;
  Darwin:arm64)
    TARGET="darwin-arm64"
    ;;
  *)
    echo "error: unsupported platform ${OS}/${ARCH} (prebuilt binaries ship for linux-x86_64 and darwin-arm64; see SPEC.md#build-from-source)" >&2
    exit 1
    ;;
esac

if [ -z "$VERSION" ]; then
  EFFECTIVE_URL="$(curl -fsSLI --proto '=https' --tlsv1.2 --connect-timeout 15 --retry 2 --retry-delay 2 \
    -o /dev/null -w '%{url_effective}' "https://github.com/${REPO}/releases/latest")"
  case "$EFFECTIVE_URL" in
    *"/releases/tag/"*)
      VERSION="${EFFECTIVE_URL##*/releases/tag/}"
      ;;
    *)
      echo "error: failed to resolve latest release tag from ${EFFECTIVE_URL}" >&2
      exit 1
      ;;
  esac
fi

if ! printf '%s\n' "$VERSION" | LC_ALL=C awk '
  NR == 1 && $0 ~ /^v(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)$/ { ok = 1; next }
  { ok = 0 }
  END { exit (NR == 1 && ok ? 0 : 1) }
'; then
  echo "error: invalid release tag '${VERSION}' (expected canonical SemVer tag vX.Y.Z)" >&2
  exit 1
fi

if [ -n "$PINNED_SHA256" ]; then
  if ! printf '%s\n' "$PINNED_SHA256" | LC_ALL=C awk '
    NR == 1 && length($0) == 64 && $0 ~ /^[0-9a-f]+$/ { ok = 1; next }
    { ok = 0 }
    END { exit (NR == 1 && ok ? 0 : 1) }
  '; then
    echo "error: invalid --sha256 '${PINNED_SHA256}' (expected 64 lowercase hex characters)" >&2
    exit 1
  fi
fi

ASSET="no-comments-${TARGET}"
BASE_URL="https://github.com/${REPO}/releases/download/${VERSION}"

TMP_DIR="$(mktemp -d -- "${TMPDIR:-/tmp}/no-comments-install.XXXXXX")"
TMP_DEST=""
cleanup() {
  if [ -n "$TMP_DIR" ]; then
    rm -rf -- "$TMP_DIR"
    TMP_DIR=""
  fi
  if [ -n "$TMP_DEST" ]; then
    rm -f -- "$TMP_DEST"
    TMP_DEST=""
  fi
}
trap cleanup EXIT
trap 'cleanup; exit 129' HUP
trap 'cleanup; exit 130' INT
trap 'cleanup; exit 143' TERM

curl -fsSL --proto '=https' --tlsv1.2 --connect-timeout 15 --retry 2 --retry-delay 2 \
  -o "${TMP_DIR}/${ASSET}" "${BASE_URL}/${ASSET}"

if [ -n "$PINNED_SHA256" ]; then
  SUM_LINE="${PINNED_SHA256}  ${ASSET}"
else
  curl -fsSL --proto '=https' --tlsv1.2 --connect-timeout 15 --retry 2 --retry-delay 2 \
    -o "${TMP_DIR}/${ASSET}.sha256" "${BASE_URL}/${ASSET}.sha256"
  SUM_LINE="$(LC_ALL=C awk -v f="$ASSET" '
    NR == 1 && length($0) == 66 + length(f) && substr($0, 65) == "  " f && substr($0, 1, 64) ~ /^[0-9a-f]+$/ { line = $0; next }
    { bad = 1 }
    END { if (NR != 1 || bad) exit 1; print line }
  ' "${TMP_DIR}/${ASSET}.sha256")"
fi

if command -v sha256sum >/dev/null 2>&1; then
  (cd -- "$TMP_DIR" && printf '%s\n' "$SUM_LINE" | sha256sum -c - >/dev/null)
elif command -v shasum >/dev/null 2>&1; then
  (cd -- "$TMP_DIR" && printf '%s\n' "$SUM_LINE" | shasum -a 256 -c - >/dev/null)
else
  echo "error: neither sha256sum nor shasum is installed for SHA-256 verification" >&2
  exit 1
fi

mkdir -p -- "$BIN_DIR"
DEST="${BIN_DIR%/}/no-comments"
if [ -L "$DEST" ] || { [ -e "$DEST" ] && [ ! -f "$DEST" ]; }; then
  echo "error: refusing to overwrite non-regular destination ${DEST}" >&2
  exit 1
fi
TMP_DEST="$(mktemp -- "${BIN_DIR%/}/.no-comments.tmp.XXXXXX")"
cp -- "${TMP_DIR}/${ASSET}" "$TMP_DEST"
chmod -- 0755 "$TMP_DEST"
mv -f -- "$TMP_DEST" "$DEST"
TMP_DEST=""

VER_OUT="$("$DEST" --version)"
echo "installed ${VER_OUT} -> ${DEST}"

case ":${PATH}:" in
  *":${BIN_DIR}:"*)
    ;;
  *)
    echo "note: add ${BIN_DIR} to your PATH to invoke \`no-comments\` directly" >&2
    ;;
esac
