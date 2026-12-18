#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

runner=(lake env)
if [[ "${1:-}" == --env ]]; then runner=(); shift; fi
if [[ $# != 0 ]]; then echo "Usage: bash scripts/verify.sh [--env]" >&2; exit 2; fi
if command -v sha256sum >/dev/null; then
  sha256sum --check evidence/lean.sha256
else
  shasum -a 256 -c evidence/lean.sha256
fi
if [[ "${#runner[@]}" == 0 ]]; then exec bash lean/check.sh "$@"; fi
exec "${runner[@]}" bash lean/check.sh "$@"
