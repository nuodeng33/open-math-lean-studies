#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
scope=$(cd -- "${1:-$(dirname "$here")}" && pwd)
d=$(mktemp -d); trap 'rm -rf "$d"' EXIT
cd "$d"
python "$scope/mf693-fast-q-frozen-source/high.py"
python "$here/fifth.py" "$scope"
python "$here/late.py" "$scope"
echo MF780_LUNIT_H38_ORIGINAL_TERMINAL_OK
