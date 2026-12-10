#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
scratch=$(mktemp -d); trap 'rm -rf "$scratch"' EXIT
cd "$scratch"
export SYMPY_GROUND_TYPES=flint
python "$here/../mf682-cramer-alt/minors.py"
python "$here/../mf679-bounded-common/749.py"
python "$here/../mf679-bounded-common/750.py"
for x in 776 777 778; do python "$here/../mf683-double-low-pivot/$x.py"; done
python "$here/project.py"
python "$here/odd-fields.py"
