#!/usr/bin/env bash
set -euo pipefail
scope=${1:-$(dirname "$(cd -- "$(dirname -- "$0")" && pwd)")}
here=$(cd -- "$(dirname -- "$0")" && pwd)
d=$(mktemp -d); trap 'rm -rf "$d"' EXIT
cd "$d"
export SYMPY_GROUND_TYPES=flint
python "$scope/mf693-fast-q-frozen-source/high.py"
python "$here/scout.py" "$scope"
