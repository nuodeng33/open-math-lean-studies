#!/usr/bin/env bash
# Build from source into a fresh directory, never reusing the project's oleans.
set -euo pipefail
cd -- "$(dirname -- "$0")"
sha256sum --check sources.sha256
lean --version | grep -F '4.24.0'
mkdir -p .lake
out="$(mktemp -d "$PWD/.lake/o6-replay.XXXXXXXX")"
deps=${REPLAY_LEAN_PATH:-}
if [[ -z "$deps" ]]; then
  lake exe cache get
  deps=$(lake env printenv LEAN_PATH)
fi
export LEAN_PATH="$out:$deps"
while read -r digest src; do
  m="${src%.lean}"
  echo "Checking $src"
  lean -j2 --trust=0 -o "$out/$m.olean" "$src" 2>&1 | tee "$out/$m.log"
done < sources.sha256
test "$(grep -c '^#print axioms ' MAISO6Paper.lean)" = "$(grep -c 'depends on axioms:' "$out/MAISO6Paper.log")"
if grep 'depends on axioms:' "$out/MAISO6Paper.log" | grep -vF '[propext, Classical.choice, Quot.sound]'; then
  echo 'Unexpected dependency; inspect log' >&2
  exit 1
fi
echo "Verified all modules. Logs: $out"
