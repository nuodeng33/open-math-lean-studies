#!/usr/bin/env bash
set -euo pipefail
d=$(cd "$(dirname "$0")" && pwd)
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
gzip -dc "$d/critical-a1-original-matrix-mod23-477.json.gz" >"$t/rows.json"
gzip -dc "$d/critical-a1-minors-exact-457.json.gz" >"$t/minors.json"
python -u "$d/mf480-regular-jacobian.py" "$d/mf474-fast-odd-r-fibers.py" "$d/critical-a1-23-odd-center-menu-476.json" "$t/rows.json" "$t/minors.json"
python "$d/mf481-rational-q-chart-jet.py" "$t/minors.json"
