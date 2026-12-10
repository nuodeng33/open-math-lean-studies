#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
scope=$(cd -- "${1:-$(dirname "$here")}" && pwd)
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
export SYMPY_GROUND_TYPES=flint
python "$here/full-closed-low.py" "$scope"
python "$here/full-generic-linear-low.py" "$scope"
python "$scope/mf698-q-falls-generic/high.py"
python "$here/closed-analytic.py" "$scope"
python "$here/generic-linear.py" "$scope"
