#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
for f in mf25-resonance-original-leading-rows.py outer-beta3-exact-high-weights.py outer-beta3-early-even-active.py outer-beta3-early-even-p0-fast-t.py outer-beta3-early-even-bounded-low-rigidity.py outer-beta3-early-even-punit-low-ranks.py outer-beta3-early-even-punit-pole-rigidity.py outer-beta3-early-even-punit-bounded-zero-q.py outer-beta3-early-even-punit-bounded-rigidity.py outer-beta3-early-even-punit-odd-exception.py outer-beta3-early-even-punit-next-gap.py outer-beta3-early-even-punit-high-e-poles.py outer-beta3-early-even-punit-high-e-integral-q.py outer-beta3-early-even-punit-high-e-zero-t.py outer-beta3-early-even-punit-high-unit-pivot.py outer-beta3-high-a1-q-nonzero-affine-mod10009.py; do
  sed "s@/tmp/mf25-@$work/mf25-@g" "$root/$f" > "$work/$f"
done
cd "$work"
"${PYTHON:-python3}" mf25-resonance-original-leading-rows.py
"${PYTHON:-python3}" outer-beta3-high-a1-q-nonzero-affine-mod10009.py
sed "s@/tmp/mf285-@$work/mf285-@g" "$root/outer-beta3-high-a1-q-nonzero-affine-mod10009-fibers.py" > "$work/outer-beta3-high-a1-q-nonzero-affine-mod10009-fibers.py"
"${PYTHON:-python3}" outer-beta3-high-a1-q-nonzero-affine-mod10009-fibers.py
