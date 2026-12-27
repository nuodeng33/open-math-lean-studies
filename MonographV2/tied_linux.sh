#!/usr/bin/env bash
# Invoke from a clean Linux checkout. Transfer only the host's own output tree.
set -euo pipefail
if [[ $# != 2 || $2 != /* ]]; then
  echo 'Usage: bash tied_linux.sh {base|cf|wide|split|join} ABSOLUTE_WORK_DIRECTORY' >&2
  exit 2
fi
base="$2"
out="$base/tied-$1"
joins=()
case "$1" in
  base) cases=bridge ;;
  cf) cases=002,003 ;;
  wide) cases=020,041 ;;
  split) cases=028 ;;
  join)
    cases=all
    joins=(--join "$base/tied-cf" --join "$base/tied-wide" --join "$base/tied-split")
    ;;
  *) exit 2 ;;
esac
if [[ $1 != base && $1 != join ]]; then
  joins=(--join "$base/tied-base")
fi
if [[ -f "$out/Identity.json" ]]; then
  joins+=(--resume)
fi

root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root/StructureCompetition/Lean"
test "$(cat lean-toolchain)" = "leanprover/lean4:v4.37.1"
bin=$(lean --print-prefix)/bin
packages="$PWD/.lake/packages"
"$bin/lean" --version
lake exe cache get Mathlib.Algebra.BigOperators.Fin Mathlib.Algebra.MvPolynomial.Basic \
  Mathlib.Algebra.MvPolynomial.Eval Mathlib.Data.ZMod.Basic \
  Mathlib.RingTheory.Ideal.Quotient.Operations Mathlib.Tactic.Ring Mathlib.Algebra.DualNumber

cd "$root"
df -h "$base"
driver=MonographV2/TiedBigJobs/runner.py
timeout --kill-after=30s 300m python3 -B -u "$driver" --case "$cases" \
  --bin "$bin" --packages "$packages" --output "$out" "${joins[@]}"
test -s "$out/Receipt.b64"
sha256sum "$out/Receipt.b64"
if [[ $1 == join ]]; then
  file=$(cat "$out/SHA256.txt")
  python3 -B -u MonographV2/TiedBigJobs/tests.py --case all --verify "$out/Receipt.b64" --sha "$file"
fi
