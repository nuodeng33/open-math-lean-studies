#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
for f in mf25-resonance-original-leading-rows.py mf25-resonance-first-rank-degenerate-high.py mf25-resonance-cubic-first-high.py mf25-resonance-cubic-second-low.py mf25-resonance-cubic-high-reduce.py mf25-resonance-cubic-lowdet-zero.py outer-beta3-cubic-rates.py; do
  sed "s@/tmp/mf25-@$work/mf25-@g" "$root/$f" > "$work/$f"
done
cd "$work"
for f in mf25-resonance-original-leading-rows.py mf25-resonance-first-rank-degenerate-high.py mf25-resonance-cubic-lowdet-zero.py mf25-resonance-cubic-high-reduce.py outer-beta3-cubic-rates.py; do
  "${PYTHON:-python3}" "$f"
done
