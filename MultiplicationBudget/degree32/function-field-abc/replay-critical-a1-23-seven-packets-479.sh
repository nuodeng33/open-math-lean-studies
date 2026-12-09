#!/usr/bin/env bash
set -euo pipefail
d=$(cd "$(dirname "$0")" && pwd)
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
gzip -dc "$d/critical-a1-original-matrix-mod23-477.json.gz" >"$t/rows.json"
gzip -dc "$d/critical-a1-minors-exact-457.json.gz" >"$t/minors.json"
if [[ "${1:-}" == --recompute-matrix ]]; then
 MF477_OUTPUT="$t/rebuilt.json" bash "$d/replay-original-critical-a1-matrix-export-477.sh"
 cmp "$t/rows.json" "$t/rebuilt.json"
fi
python -u "$d/mf478-original-full-fiber-exclusion.py" "$d/mf474-fast-odd-r-fibers.py" "$d/critical-a1-23-odd-center-menu-476.json" "$t/rows.json" "$t/minors.json"
