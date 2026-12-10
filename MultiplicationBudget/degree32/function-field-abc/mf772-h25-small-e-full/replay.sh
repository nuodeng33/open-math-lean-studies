#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
scope=$(cd -- "${1:-$(dirname "$here")}" && pwd)
d=$(mktemp -d); trap 'rm -rf "$d"' EXIT
cd "$d"
python "$scope/mf698-q-falls-generic/high.py"
python "$scope/mf762-original-low-three-eighths-axis/full-low.py" "$scope"
python "$here/quadratic.py" two
python "$here/recenter.py" two
python "$here/late.py" "$scope"
echo MF772_SMALL_E_SCOPE_FULL_ORIGINAL_OK
