#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
scratch=$(mktemp -d); trap 'rm -rf "$scratch"' EXIT
cd "$scratch"
export SYMPY_GROUND_TYPES=flint
python "$here/../mf682-cramer-alt/minors.py"
for x in 789 790 791 792; do python "$here/$x.py"; done
