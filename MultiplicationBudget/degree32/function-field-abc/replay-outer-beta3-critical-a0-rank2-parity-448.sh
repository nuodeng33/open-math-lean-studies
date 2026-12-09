#!/usr/bin/env bash
set -euo pipefail
d=$(cd "$(dirname "$0")" && pwd)
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
MF_A0_NORMS_448="$t/norms.json" bash "$d/replay-outer-beta3-critical-a0-norms-444.sh"
cmp "$t/norms.json" "$d/mf444-a0-rank2-norms.json"
bash "$d/replay-outer-beta3-critical-a0-rminus1-445.sh"
python "$d/mf448-a0-norm-parity.py" "$t/norms.json"
