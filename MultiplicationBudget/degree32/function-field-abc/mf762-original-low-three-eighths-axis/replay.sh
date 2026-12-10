#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
scope=$(cd -- "${1:-$(dirname "$here")}" && pwd)
d=$(mktemp -d); trap 'rm -rf "$d"' EXIT
cd "$d"
python "$scope/mf698-q-falls-generic/high.py"
python "$here/full-low.py" "$scope"
python "$here/axis.py" linear
python "$here/axis.py" all
