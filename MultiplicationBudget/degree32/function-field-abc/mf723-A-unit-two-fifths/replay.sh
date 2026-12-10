#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
scope=${1:-$(dirname "$here")}
scope=$(cd "$scope" && pwd)
d=$(mktemp -d); trap 'rm -rf "$d"' EXIT
cd "$d"
export SYMPY_GROUND_TYPES=flint
python "$scope/mf698-q-falls-generic/high.py"
python "$scope/mf698-q-falls-generic/low.py"
python "$here/arbitrary-freeze.py" "$scope"
python "$here/pure-quartic.py" "$scope"
