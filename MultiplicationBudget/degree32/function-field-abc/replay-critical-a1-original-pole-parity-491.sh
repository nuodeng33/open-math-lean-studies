#!/usr/bin/env bash
set -euo pipefail
d=$(cd "$(dirname "$0")" && pwd)
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
f="$d/critical-R9-weight13-mod23-489.json"
if [[ "${1:-}" == --recompute ]]; then
 MF477_OUTPUT="$t/R9.json" bash "$d/replay-original-critical-R9-489.sh"
 cmp "$t/R9.json" "$f"
fi
python "$d/mf490-R9-monic-direct.py" "$f"
gzip -dc "$d/critical-a1-original-matrix-mod23-477.json.gz" >"$t/rows.json"
gzip -dc "$d/critical-a1-minors-exact-457.json.gz" >"$t/minors.json"
python -u "$d/mf489-critical-R9-six-packets.py" "$d/mf474-fast-odd-r-fibers.py" "$d/critical-a1-23-odd-center-menu-476.json" "$t/rows.json" "$t/minors.json" "$f"
