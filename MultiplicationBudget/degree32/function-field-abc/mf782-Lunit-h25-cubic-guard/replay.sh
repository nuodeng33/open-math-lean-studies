#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
scope=$(cd -- "${1:-$(dirname "$here")}" && pwd)
d=$(mktemp -d); trap 'rm -rf "$d"' EXIT
cd "$d"
python "$scope/mf693-fast-q-frozen-source/high.py"
python "$here/first.py" "$scope" | tee first.log
python "$here/second.py" "$scope" | tee second.log
python "$here/verify.py" first.log second.log
