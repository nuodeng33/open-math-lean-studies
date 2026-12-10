#!/usr/bin/env bash
set -euo pipefail
d=$(cd "$(dirname "$0")" && pwd)
bash "$d/replay-pzero-double-early-unequal-505.sh"
for py in mf506-early-both-weights.py mf507-early-odd-bounded-quadratic.py mf508-bounded-double-early-equality.py mf510-bounded-double-early-runit.py;do
 python -u "$d/$py" "$d"
done
printf '511 MF25_DOUBLE_EARLY_PZERO_RUNIT_ALL_RATES_CLOSED\n'
