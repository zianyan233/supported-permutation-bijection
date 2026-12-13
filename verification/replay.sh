#!/usr/bin/env bash
# From package root, after mathlib is available. Compiled outputs go to
# a unique directory; no project .olean is taken from a previous run.
set -euo pipefail
case "${1:-}" in
  "") cd lean; exec lake env bash ../verification/replay.sh --prepared ;;
  --local) cd lean ;;
  --prepared) ;;
  *) echo 'Usage: bash verification/replay.sh [--local]' >&2; exit 2 ;;
esac
test -f Answer.lean
export LEAN_NUM_THREADS=1
unset PYTHONOPTIMIZE
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work:${LEAN_PATH:-}"
lean --version | grep -F 'version 4.33.1'
modules=(SwitchPath Incidence Unclone Eliminate Assemble Descend Surject Crossing Permute Matrix Objects Weighted Local Edges Placement Answer)
for mod in "${modules[@]}"; do
    lean -j1 -DwarningAsError=true -o "$work/$mod.olean" "$mod.lean" >"$work/$mod.log" 2>&1 ||
        { cat "$work/$mod.log"; exit 1; }
    cat "$work/$mod.log" | tee -a "$work/axioms.txt"
done
diff -u ../verification/axioms.txt "$work/axioms.txt"
python3 ../verification/check.py "$work/axioms.txt"
