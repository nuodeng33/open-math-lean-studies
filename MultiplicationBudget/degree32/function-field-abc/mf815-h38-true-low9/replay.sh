#!/usr/bin/env bash
set -euo pipefail
scope=$1
here=$(cd -- "$(dirname -- "$0")" && pwd)
v=$(mktemp -d); trap 'rm -rf "$v"' EXIT
cd "$v"
export SYMPY_GROUND_TYPES=flint
python "$scope/mf693-fast-q-frozen-source/high.py"
python "$here/late.py" "$scope"
