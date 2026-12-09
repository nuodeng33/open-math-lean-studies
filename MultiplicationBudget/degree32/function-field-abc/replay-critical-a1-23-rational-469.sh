#!/usr/bin/env bash
set -euo pipefail
d=$(cd "$(dirname "$0")" && pwd)
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
gzip -dc "$d/critical-a1-minors-exact-457.json.gz" >"$t/minors.json"
gzip -dc "$d/critical-a1-resultants-exact-458.json.gz" >"$t/resultants.json"
python "$d/mf468-critical-a1-rational-finite.py" "$t/resultants.json" "$t/minors.json"
MF_CRITICAL_MINORS_469="$t/minors.json" bash "$d/replay-original-critical-a1-23-rational-469.sh"
