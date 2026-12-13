#!/usr/bin/env bash
# Python 3.10+; use a normal interpreter without optimization.
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")/.."
python3 verification/check.py
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
for pair in verification/jucys:verification/cert verification/crossing:verification/crossing verification/verify:verification/exact verification/verify5:verification/exact5 review:review; do
  source="${pair%:*}"
  dest="${pair#*:}"
  python3 "$source.py" >"$work/result.log"
  diff -u "$dest.log" "$work/result.log"
  printf '%s passed.\n' "$source.py"
done
