#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
for f in mf25-resonance-original-leading-rows.py outer-beta3-exact-high-weights.py outer-beta3-early-even-active.py outer-beta3-early-even-p0-fast-t.py outer-beta3-early-even-bounded-low-rigidity.py outer-beta3-early-even-bounded-tilt-rigidity.py outer-beta3-early-even-bounded-feedback-gap.py outer-beta3-early-even-bounded-frozen-obstruction.py outer-beta3-early-even-bounded-cubic-obstruction.py outer-beta3-early-even-bounded-allzero-next.py outer-beta3-early-even-bounded-allzero-low-combination.py; do
  sed "s@/tmp/mf25-@$work/mf25-@g" "$root/$f" > "$work/$f"
done
cd "$work"
"${PYTHON:-python3}" mf25-resonance-original-leading-rows.py
MF25_SOURCE="$root" "${PYTHON:-python3}" outer-beta3-early-even-bounded-allzero-low-combination.py
