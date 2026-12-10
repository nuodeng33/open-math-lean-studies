#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
scratch=$(mktemp -d); trap 'rm -rf "$scratch"' EXIT
cd "$scratch"
export SYMPY_GROUND_TYPES=flint
python "$here/../mf679-bounded-common/749.py"
python "$here/../mf679-bounded-common/750.py"
for x in project rational at11; do python "$here/$x.py"; done
echo OFF_COMMON_REGULAR_D0_NONZERO_NO_ODD
