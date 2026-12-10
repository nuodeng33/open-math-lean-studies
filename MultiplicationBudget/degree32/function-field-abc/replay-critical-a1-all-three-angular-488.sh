#!/usr/bin/env bash
set -euo pipefail
d=$(cd "$(dirname "$0")" && pwd)
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
python "$d/mf440-rankloss-base-centers.py"
gzip -dc "$d/critical-a1-angular-matrix-mod23-484.json.gz" >"$t/matrix.json"
if [[ "${1:-}" == --recompute ]]; then
 MF477_OUTPUT="$t/fresh.json" bash "$d/replay-original-critical-a1-angular-matrix-484.sh"
 cmp "$t/matrix.json" "$t/fresh.json"
fi
python -u "$d/mf488-angular-full-closure.py" "$t/matrix.json"
