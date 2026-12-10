#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
scratch=$(mktemp -d); trap 'rm -rf "$scratch"' EXIT
cd "$scratch"
export SYMPY_GROUND_TYPES=flint
python "$here/../mf695-fast-t-source-cone/high.py"
python "$here/../mf695-fast-t-source-cone/low.py"
python "$here/../mf695-fast-t-source-cone/base.py"
python "$here/s-zero.py"
python "$here/frozen-W-coeff.py"
