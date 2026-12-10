#!/usr/bin/env bash
set -euo pipefail
d=$(cd "$(dirname "$0")" && pwd)
bash "$d/replay-outer-beta3-early-even-bounded-allzero-next.sh"
python - <<'PY'
from sympy import symbols, expand
e,h=symbols("e h")
vY=(2+2*e)*h-22*h
vD10=e*h-2*h
vD4=-8*h
assert expand(vY-2*(vD10+vD4))==0
print("503 MF25_ORIGINAL_LOW_ALLZERO_EVEN_POLE")
PY
