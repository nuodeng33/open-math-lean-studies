#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
scratch=$(mktemp -d); trap 'rm -rf "$scratch"' EXIT
cd "$scratch"
export SYMPY_GROUND_TYPES=flint
python "$here/../mf698-q-falls-generic/high.py"
python "$here/../mf698-q-falls-generic/low.py"
python "$here/../mf698-q-falls-generic/base.py"
python "$here/base.py"
python "$here/shift.py"
