#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
# Resolve the toolchain even if only the elan shims are on PATH.
prefix=$(lean --print-prefix)
export PATH="$prefix/bin:$PATH"
version=$(lean --version)
echo "$version"
[[ "$version" == *"version 4.34.1,"* ]] || { echo "Expected Lean 4.34.1" >&2; exit 1; }
if [[ -z "${MATHLIB_PATH:-}" ]]; then
  MATHLIB_PATH=$(lake env printenv LEAN_PATH)
fi
export MATHLIB_PATH
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
exec python3 -I -S -u lean/check.py
