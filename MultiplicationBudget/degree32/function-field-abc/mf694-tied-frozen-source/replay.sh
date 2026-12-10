#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
scratch=$(mktemp -d); trap 'rm -rf "$scratch"' EXIT
cd "$scratch"
export SYMPY_GROUND_TYPES=flint
python "$here/../mf693-fast-q-frozen-source/high.py"
python "$here/../mf693-fast-q-frozen-source/unforced-low.py"
python "$here/low.py"
python "$here/cert.py"
