#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
sha256sum -c sources.sha256
lean --version
if [[ -n "${REPLAY_LEAN_PATH:-}" ]]; then
  deps="${REPLAY_LEAN_PATH:-}"
else
  mapfile -t mods < <(awk '/^import Mathlib([.]|$)/ {print $2}' -- *.lean | sort -u)
  lake exe cache get "${mods[@]}"
  deps=$(lake env printenv LEAN_PATH)
fi
out=$(mktemp -d)
echo "Replay artifacts: $out"
export LEAN_PATH="$out:$deps"
while read -r sha file; do
  mod=${file%.lean}
  lean -j1 --trust=0 -o "$out/$mod.olean" "$file" | tee "$out/$mod.log"
done < sources.sha256
python3 check-axioms.py "$out"

if [[ "${RUN_SMOKE:-0}" == 1 ]]; then
  lean -j1 --trust=0 RunSelection.lean
fi
