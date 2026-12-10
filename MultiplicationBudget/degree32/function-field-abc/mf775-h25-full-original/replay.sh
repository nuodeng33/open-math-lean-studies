#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
scope=$(cd -- "${1:-$(dirname "$here")}" && pwd)
d=$(mktemp -d); trap 'rm -rf "$d"' EXIT
cd "$d"
python "$scope/mf698-q-falls-generic/high.py"
python "$scope/mf762-original-low-three-eighths-axis/full-low.py" "$scope"
python "$here/full-first.py" "$scope"
python "$here/early-low-ideal.py" two
python "$here/c5-cubic.py" two
python "$here/weighted.py" two
python "$scope/mf728-A-unit-two-fifths-late/late.py" "$scope"
python "$scope/mf748-A-unit-two-fifths-closure/first.py" "$scope"
python "$scope/mf748-A-unit-two-fifths-closure/second.py" "$scope"
echo MF775_H25_FULL_ORIGINAL_COMPONENTS_OK
