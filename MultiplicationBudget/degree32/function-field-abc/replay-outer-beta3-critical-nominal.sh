#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export PYTHONHASHSEED=0
run() {
  # The existing generators use absolute /tmp names; isolate those files
  # without changing any coefficient extraction or polynomial identities.
  sed "s@/tmp/mf25-@$work/mf25-@g" "$root/$1" > "$work/run.py"
  "${PYTHON:-python3}" "$work/run.py"
}
run mf25-resonance-original-leading-rows.py
run mf25-resonance-one-parameter-active.py
run outer-beta3-unbounded-normal-scout.py
run outer-beta3-unbounded-qfast-pivots.py
run outer-beta3-critical-commonJ.py
run outer-beta3-critical-vertical.py
run outer-beta3-exact-high-weights.py
run outer-beta3-critical-lost-t17.py
run outer-beta3-critical-lost-s23.py
run outer-beta3-unbounded-tfast-pivots.py
run outer-beta3-unequal-lost-first.py
run outer-beta3-unequal-lost-second.py
