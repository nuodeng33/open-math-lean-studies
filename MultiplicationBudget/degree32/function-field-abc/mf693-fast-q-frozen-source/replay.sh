#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
scratch=$(mktemp -d); trap 'rm -rf "$scratch"' EXIT
cd "$scratch"
export SYMPY_GROUND_TYPES=flint
for x in high unforced-low low-jacobian cert; do python "$here/$x.py"; done
