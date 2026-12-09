#!/usr/bin/env bash
set -euo pipefail
d=$(cd "$(dirname "$0")" && pwd)
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
python "$d/mf440-rankloss-base-centers.py"
nice -n 19 python -u "$d/mf434-exact-rankloss-tangent-certified.py" "$d/strict-low-regular-numerators-408.json" "$d/mf427-odd-packets.json" "$t/directions"
cmp "$t/directions" "$d/mf435-exact-tangent-roots.json"
export MF_TANGENT_ROOTS_440="$t/directions"
bash "$d/replay-outer-beta3-strict-low-angular-a0-439.sh"
bash "$d/replay-outer-beta3-strict-low-angular-rank3-438.sh"
