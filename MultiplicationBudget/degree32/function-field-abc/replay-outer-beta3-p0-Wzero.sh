#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
for f in mf25-resonance-original-leading-rows.py mf25-resonance-p0-Wzero-generate.py mf25-p0-Wzero-Dloss.py mf25-p0-Wzero-Dloss-high.py outer-beta3-p0-Wzero-high.py outer-beta3-p0-Wzero-regular.py outer-beta3-p0-Wzero-Dloss.py; do
  sed "s@/tmp/mf25-@$work/mf25-@g" "$root/$f" > "$work/$f"
done
cd "$work"
"${PYTHON:-python3}" mf25-resonance-original-leading-rows.py
for free in k h; do
  "${PYTHON:-python3}" outer-beta3-p0-Wzero-high.py "$free"
  "${PYTHON:-python3}" mf25-p0-Wzero-Dloss.py "$free"
  "${PYTHON:-python3}" mf25-p0-Wzero-Dloss-high.py "$free"
done
"${PYTHON:-python3}" outer-beta3-p0-Wzero-regular.py
"${PYTHON:-python3}" outer-beta3-p0-Wzero-Dloss.py
