#!/usr/bin/env bash
set -euo pipefail
d=$(cd "$(dirname "$0")" && pwd)
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
gzip -dc "$d/critical-a1-resultants-exact-458.json.gz" >"$t/projected.json"
factor="$d/critical-a1-23-odd-r-factors-476.json"
if [[ "${1:-}" == --recompute-projection ]]; then
 bash "$d/replay-critical-a1-23-projection-473.sh" "$t/r-factors.json"
 cmp "$t/r-factors.json" "$factor"
fi
python "$d/mf474-fast-odd-r-fibers.py" "$t/projected.json" "$factor" "$t/menu.json"
cmp "$t/menu.json" "$d/critical-a1-23-odd-center-menu-476.json"
python "$d/mf472-independent-small-fibers.py" "$t/projected.json" "$factor" "$t/menu-small.json"
python - "$t/menu.json" "$t/menu-small.json" <<'PY'
import json,sys
full,small=[json.load(open(x)) for x in sys.argv[1:]]
assert small==[v for v in full if v[0]<=9],(small,full)
assert [(d,sum(v[3] for v in full if v[0]==d)) for d in sorted(set(v[0] for v in full))]==[(1,6),(3,3),(5,2),(7,1),(9,1),(79,1),(83,1),(123,1),(293,1)]
print('476 MF25_CRITICAL_A1_17_NECESSARY_ODD_CENTERS')
PY
