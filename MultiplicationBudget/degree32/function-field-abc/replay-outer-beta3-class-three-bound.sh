#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
for f in mf25-resonance-original-leading-rows.py outer-beta3-class-three-bound.py; do
  sed "s@/tmp/mf25-@$work/mf25-@g" "$root/$f" > "$work/$f"
  "${PYTHON:-python3}" "$work/$f"
done
