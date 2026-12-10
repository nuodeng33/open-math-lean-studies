#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
scope=${1:-$(dirname "$here")}
scope=$(cd "$scope" && pwd)
scratch=$(mktemp -d); trap 'rm -rf "$scratch"' EXIT
cd "$scratch"
export SYMPY_GROUND_TYPES=flint
python "$here/full-late-axis.py" "$scope"
python "$scope/mf698-q-falls-generic/high.py"
python "$scope/mf698-q-falls-generic/low.py"
python "$here/scout.py" "$scope"
