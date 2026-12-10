#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
for f in mf25-resonance-original-leading-rows.py outer-beta3-exact-high-weights.py outer-beta3-early-even-active.py outer-beta3-early-even-p0-fast-t.py outer-beta3-early-even-p0-fast-q.py outer-beta3-early-even-p0-tied.py; do
 sed "s@/tmp/mf25-@$work/mf25-@g" "$root/$f" > "$work/$f"
done
cd "$work"
cp "$here/body.py" body.py
python mf25-resonance-original-leading-rows.py > generator.log
for f in outer-beta3-early-even-p0-fast-t.py outer-beta3-early-even-p0-fast-q.py outer-beta3-early-even-p0-tied.py; do python "$f"; done
python body.py
