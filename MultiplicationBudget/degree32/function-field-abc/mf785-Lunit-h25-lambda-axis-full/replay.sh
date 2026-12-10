#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
log=$(mktemp); trap 'rm -f "$log"' EXIT
bash "$here/replay-raw.sh" "${1:-$(dirname "$here")}" | tee "$log"
python "$here/verify.py" "$log"
