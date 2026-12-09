#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
for f in mf25-resonance-original-leading-rows.py mf25-resonance-p0-one-parameter-active.py outer-beta3-p0-regular.py; do
  sed "s@/tmp/mf25-@$work/mf25-@g" "$root/$f" > "$work/$f"
done
cd "$work"
"${PYTHON:-python3}" mf25-resonance-original-leading-rows.py
"${PYTHON:-python3}" outer-beta3-p0-regular.py
