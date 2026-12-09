#!/usr/bin/env bash
# Input: exact critical high/low row pickles from the ledger generators.
# The CRT input also requires the exact exceptional two-row projections.
# Set PYTHONPATH with Python flint + sympy available before acquisition.
set -euo pipefail
cd -- "$(dirname -- "$0")"
export OPENBLAS_NUM_THREADS=1
exec 9>/tmp/mf25-research.lock
flock -n 9
python -u mf25-critical-prefix-factor-first.py --project-only
python -u mf25-critical-prefix-exceptional-support.py
for tag in Fzero qzero; do
  runner=/tmp/mf25-critical-prefix-exceptional-crt-$tag.py
  sed "s/TAG/$tag/g" mf25-critical-prefix-exceptional-crt-template.py > "$runner"
  python -u "$runner"
done
python -u mf25-critical-prefix-cancel-check.py
python -u mf25-critical-prefix-exceptional-high-screen.py
cp mf25-critical-normal-Hlift-helpers.py /tmp/mf25-critical-normal-Hlift-helpers.py
for part in inf inf-lift blowup guard-factors large-fields; do
  python -u "mf25-critical-normal-$part.py"
done
python -u mf25-critical-normal-raw-norms.py 65537 23
