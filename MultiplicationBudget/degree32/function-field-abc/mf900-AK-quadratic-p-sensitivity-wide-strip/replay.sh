#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
scope=$(cd -- "${1:-$(dirname "$here")}" && pwd)
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
export SYMPY_GROUND_TYPES=flint
python "$scope/mf698-q-falls-generic/high.py"
python "$here/generate-early.py" "$scope"
python "$here/early-curvature.py" "$scope"
python "$here/generate-late.py" "$scope"
python "$here/mixed-late.py" "$scope"
