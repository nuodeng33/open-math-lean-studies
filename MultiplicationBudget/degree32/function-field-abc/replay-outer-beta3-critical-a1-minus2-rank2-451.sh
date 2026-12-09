#!/usr/bin/env bash
set -euo pipefail
d=$(cd "$(dirname "$0")" && pwd)
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
export MF_MINUS2_NORM_451="$t/norm.json"
bash "$d/replay-outer-beta3-critical-a1-minus2-norm-449.sh"
cmp "$MF_MINUS2_NORM_451" "$d/mf449-critical-a1-minus2-norm.json"
python "$d/mf451-minus2-norm-parity.py" "$MF_MINUS2_NORM_451"
bash "$d/replay-outer-beta3-critical-a1-minus2-local-450.sh"
bash "$d/replay-outer-beta3-critical-a1-minus2-exception-451.sh"
