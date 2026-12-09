#!/usr/bin/env bash
set -euo pipefail
d=$(cd "$(dirname "$0")" && pwd)
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
gzip -dc "$d/critical-a1-minors-exact-457.json.gz" >"$t/minors.json"
gzip -dc "$d/critical-a1-resultants-exact-458.json.gz" >"$t/resultants.json"
if [[ "${1:-}" == --recompute ]]; then
 MF466_MINORS="$t/gen-minors.json" bash "$d/replay-critical-a1-minors-exact-457.sh"
 cmp "$t/minors.json" "$t/gen-minors.json"
 python "$d/mf458-bivariate-exact-resultants.py" "$t/gen-minors.json" "$t/gen-resultants.json"
 cmp "$t/resultants.json" "$t/gen-resultants.json"
fi
python "$d/mf466-critical-a1-23-integrality.py" "$t/minors.json" "$t/resultants.json"
