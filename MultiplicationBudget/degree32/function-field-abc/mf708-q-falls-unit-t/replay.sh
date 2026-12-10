#!/usr/bin/env bash
set -euo pipefail
scope=${1:-$(dirname "$(cd -- "$(dirname -- "$0")" && pwd)")}
here=$(cd -- "$(dirname -- "$0")" && pwd)
d=$(mktemp -d); trap 'rm -rf "$d"' EXIT
cd "$d"
export SYMPY_GROUND_TYPES=flint
python "$scope/mf698-q-falls-generic/high.py"
python "$scope/mf698-q-falls-generic/low.py"
python "$here/generic.py"
python "$here/exception.py"
