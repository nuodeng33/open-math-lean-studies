#!/usr/bin/env bash
set -euo pipefail
d=$(cd "$(dirname "$0")" && pwd)
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
src="$d/strict-low-qcube-system-500.txt"
if [[ "${1:-}" == --recompute ]]; then
 MF502_SYSTEM="$t/low.txt" bash "$d/replay-original-strict-low-qcube-500.sh"
 cmp "$t/low.txt" "$src"
fi
python "$d/mf501-strict-low-qcube-eliminate.py" "$src"
