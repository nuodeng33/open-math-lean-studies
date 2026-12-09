#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
for f in mf25-resonance-original-leading-rows.py outer-beta3-exact-high-weights.py outer-beta3-early-even-active.py outer-beta3-early-even-p0-fast-t.py outer-beta3-early-even-bounded-low-rigidity.py outer-beta3-early-even-punit-low-ranks.py outer-beta3-early-even-punit-pole-rigidity.py outer-beta3-early-even-punit-bounded-zero-q.py outer-beta3-early-even-punit-bounded-rigidity.py outer-beta3-early-even-punit-odd-exception.py outer-beta3-early-even-punit-next-gap.py outer-beta3-early-even-punit-high-e-poles.py outer-beta3-early-even-punit-high-e-integral-q.py outer-beta3-early-even-punit-high-e-zero-t.py outer-beta3-early-even-punit-high-unit-pivot.py outer-beta3-early-even-punit-high-a1-degree61.py outer-beta3-early-even-punit-high-a1-high-resultant.py; do
  sed "s@/tmp/mf25-@$work/mf25-@g" "$root/$f" > "$work/$f"
done
cd "$work"
"${PYTHON:-python3}" mf25-resonance-original-leading-rows.py
"${PYTHON:-python3}" outer-beta3-early-even-punit-high-a1-degree61.py
test -s mf277-exact-linear-b.json
sha256sum mf277-exact-linear-b.json
"${PYTHON:-python3}" outer-beta3-early-even-punit-high-a1-high-resultant.py
