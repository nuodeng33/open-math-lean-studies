#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
exec "${PYTHON:-python3}" outer-beta3-early-even-critical-tie-low-gcd.py
