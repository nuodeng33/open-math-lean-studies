#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
for f in mf25-resonance-original-leading-rows.py mf25-resonance-active-low-singular-high.py mf25-resonance-one-parameter-active.py outer-beta3-Dzero-high.py outer-beta3-Dzero-ordinary-pivots.py outer-beta3-Dzero-lost-pivots.py; do
  sed "s@/tmp/mf25-@$work/mf25-@g" "$root/$f" > "$work/$f"
done
cp "$root/outer-beta3-Dzero-residue-seeds.json" "$work/"
cd "$work"
"${PYTHON:-python3}" mf25-resonance-original-leading-rows.py
for free in a l; do
  "${PYTHON:-python3}" outer-beta3-Dzero-high.py "$free"
  "${PYTHON:-python3}" outer-beta3-Dzero-ordinary-pivots.py "$free"
  "${PYTHON:-python3}" outer-beta3-Dzero-lost-pivots.py "$free"
done
