#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
scope=${1:-$(dirname "$here")}
scope=$(cd "$scope" && pwd)
d=$(mktemp -d); trap 'rm -rf "$d"' EXIT
cd "$d"
export SYMPY_GROUND_TYPES=flint
python "$scope/mf693-fast-q-frozen-source/high.py"
python "$here/exact.py" "$scope"
python "$here/frozen.py" "$scope"
