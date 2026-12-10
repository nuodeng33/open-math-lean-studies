#!/usr/bin/env bash
set -euo pipefail
d=$(cd "$(dirname "$0")" && pwd)
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
src="$d/critical-tied-low-system-494.txt"
if [[ "${1:-}" == --recompute ]]; then
  MF498_TIED_SYSTEM="$t/low.txt" bash "$d/replay-original-critical-tied-low-494.sh"
  cmp "$t/low.txt" "$src"
fi
python "$d/mf495-critical-tied-rank2-projection.py" "$src" "$t/minors.txt"
python "$d/mf496-critical-tied-rank2-resultants.py" "$t/minors.txt"
python "$d/mf497-critical-tied-cubic-specialization.py" "$src" "$t/minors.txt"
