#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
for f in mf25-resonance-original-leading-rows.py mf25-resonance-active-Wzero-generate.py mf25-Wzero-z-field-freeze.py mf25-Wzero-lowdet-rational-shape.py mf25-Wzero-lowdet-rational-aug.py mf25-Wzero-lowdet-rational-high.py mf25-Wzero-lowdet-rational-project.py outer-beta3-Wzero-Dzero-rates.py outer-beta3-Wzero-Dzero-lowdet-guard.py; do
  sed "s@/tmp/mf25-@$work/mf25-@g" "$root/$f" > "$work/$f"
done
cd "$work"
"${PYTHON:-python3}" mf25-resonance-original-leading-rows.py
for free in k h; do "${PYTHON:-python3}" mf25-resonance-active-Wzero-generate.py "$free"; done
"${PYTHON:-python3}" mf25-Wzero-lowdet-rational-shape.py
for free in k h; do
  "${PYTHON:-python3}" mf25-Wzero-lowdet-rational-aug.py "$free"
  "${PYTHON:-python3}" mf25-Wzero-lowdet-rational-high.py "$free"
done
"${PYTHON:-python3}" outer-beta3-Wzero-Dzero-rates.py
for free in k h; do "${PYTHON:-python3}" outer-beta3-Wzero-Dzero-lowdet-guard.py "$free"; done
