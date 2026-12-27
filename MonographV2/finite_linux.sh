#!/usr/bin/env bash
# Run a Chapter 3 checker against its pinned library tree.
set -euo pipefail

if [[ $# != 2 ]]; then
  echo "Usage: bash finite_linux.sh {019|193|short193} ABSOLUTE_OUTPUT_DIRECTORY" >&2
  exit 2
fi
case "$1" in
  019) driver=Compact019; flags=(--jobs 2); receipt=all.b64 ;;
  193) driver=SplitJobs; flags=(--case 193); receipt=Receipt.b64 ;;
  short193) driver=Short193; flags=(--case 193); receipt=Receipt.b64 ;;
  *) echo "Expected 019, 193 or short193" >&2; exit 2 ;;
esac
case "$2" in
  /*) work=$2 ;;
  *) echo "Use an absolute directory for the checkpoint" >&2; exit 2 ;;
esac

root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
script="MonographV2/$driver/replay.py"
if [[ $1 == 019 ]]; then
  python3 -B "$script"
else
  python3 -B "$script" --case 193
fi

cd StructureCompetition/Lean
test "$(cat lean-toolchain)" = "leanprover/lean4:v4.37.1"
lean --version
bin=$(lean --print-prefix)/bin
packages="$PWD/.lake/packages"
# Include the dual-number model for the four original direction variables.
lake exe cache get Mathlib.Algebra.BigOperators.Fin Mathlib.Algebra.MvPolynomial.Basic \
  Mathlib.Algebra.MvPolynomial.Eval Mathlib.Data.ZMod.Basic \
  Mathlib.RingTheory.Ideal.Quotient.Operations Mathlib.Tactic.Ring Mathlib.Algebra.DualNumber
cd "$root"
if [[ -f $work/Identity.json ]]; then
  flags+=(--resume)
fi
df -h "$PWD"
# Leave time to preserve an interrupted check on a hosted Linux runner.
timeout --kill-after=30s 300m python3 -B -u "$script" "${flags[@]}" \
  --bin "$bin" --packages "$packages" --output "$work"
test -s "$work/$receipt"
sha256sum "$work/$receipt"
