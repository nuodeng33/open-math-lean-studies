#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
for f in mf25-resonance-original-leading-rows.py mf25-Wzero-z-field-freeze.py mf25-Wzero-inactive-low-obstruction.py mf25-Wzero-inactive-low-fibers.py outer-beta3-Wzero-inactive-z19.py; do
  sed "s@/tmp/mf25-@$work/mf25-@g" "$root/$f" > "$work/$f"
done
cd "$work"
for f in mf25-resonance-original-leading-rows.py mf25-Wzero-inactive-low-obstruction.py mf25-Wzero-inactive-low-fibers.py outer-beta3-Wzero-inactive-z19.py; do
  "${PYTHON:-python3}" "$f"
done
