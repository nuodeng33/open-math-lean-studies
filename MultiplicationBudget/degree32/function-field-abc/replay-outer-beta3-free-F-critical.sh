#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
for f in mf25-resonance-original-leading-rows.py outer-beta3-free-F-compatible-even.py outer-beta3-free-F-critical.py outer-beta3-free-F-critical-A1-loss.py; do
  sed "s@/tmp/mf25-@$work/mf25-@g" "$root/$f" > "$work/$f"
  "${PYTHON:-python3}" "$work/$f"
done
