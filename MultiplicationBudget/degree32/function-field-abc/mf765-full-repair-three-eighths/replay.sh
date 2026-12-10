#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
scope=$(cd -- "${1:-$(dirname "$here")}" && pwd)
base="$scope/mf762-original-low-three-eighths-axis"
d=$(mktemp -d); trap 'rm -rf "$d"' EXIT
cd "$d"
python "$scope/mf698-q-falls-generic/high.py"
python "$base/full-low.py" "$scope"
python "$scope/mf733-A-unit-three-eighths-exact-base/phase.py" "$scope"
python "$here/geometry-cubic.py" "$scope"
python "$here/cubic-center.py" "$scope"
python "$here/bridge.py" "$scope"
python "$here/reference-fourth.py" linear
python "$base/axis.py" all
python "$scope/mf742-A-unit-three-eighths-closure/quadratic.py" "$scope"
python "$scope/mf742-A-unit-three-eighths-closure/late.py" "$scope"
printf 'MF765_FULL_ORIGINAL_H3_8_COMPONENTS_OK\n'
