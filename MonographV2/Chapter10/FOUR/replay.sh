#!/usr/bin/env bash
# Rebuild all 59 local proof sources; no downloaded project .olean is used.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
MATHLIB="$(cd "${1:?usage: bash replay.sh /path/to/mathlib4-pinned-checkout}" && pwd)"
PIN=58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf
test "$(git -C "$MATHLIB" rev-parse HEAD)" = "$PIN"
cmp "$ROOT/mathlib-lake-manifest.json" "$MATHLIB/lake-manifest.json"
git -C "$MATHLIB" diff --quiet
git -C "$MATHLIB" diff --cached --quiet
cd "$ROOT"
sha256sum -c SHA256SUMS
# The pinned checkout and its dependencies must already be built or have
# official Mathlib cache objects. Resolve their exact Lake search path.
DEP_PATH="$(cd "$MATHLIB" && lake env printenv LEAN_PATH)"
# Lake normally returns absolute paths; normalize any relative entry.
DEP_PATH="$(python3 - "$MATHLIB" "$DEP_PATH" <<'PY'
import os,sys
print(':'.join(os.path.abspath(os.path.join(sys.argv[1],p)) for p in sys.argv[2].split(':') if p))
PY
)"
cd "$ROOT"
LEAN_BIN="$(lean --print-prefix)/bin"
test -x "$LEAN_BIN/leanchecker"
"$LEAN_BIN/lean" --version | grep -F '4.37.1'
"$LEAN_BIN/lean" --version | grep -F '6be762c'
BUILD="$(mktemp -d "$ROOT/replay-build.XXXXXX")"
echo "New independent objects and receipts: $BUILD"
mkdir -p "$BUILD/objects" "$BUILD/logs"
export LEAN_PATH="$BUILD/objects:$DEP_PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
cd "$ROOT/src"
while IFS= read -r module; do
  [[ -z "$module" ]] && continue
  rel="${module//./\/}"
  mkdir -p "$BUILD/objects/$(dirname "$rel")"
  echo "REPLAY $module"
  "$LEAN_BIN/lean" --trust=0 -DwarningAsError=true -o "$BUILD/objects/$rel.olean" "$rel.lean" >"$BUILD/logs/$module.log" 2>&1 || { cat "$BUILD/logs/$module.log"; exit 1; }
  "$LEAN_BIN/leanchecker" -v "$module" >"$BUILD/logs/$module.checker.log" 2>&1 || { cat "$BUILD/logs/$module.checker.log"; exit 1; }
done < "$ROOT/module-order.txt"
# Independent exact declarations / axiom reports on the newly built graph.
cat > "$BUILD/Audit.lean" <<'LEAN'
import FourNormDistance
#print axioms MF01.FourBoundary.original_FOUR_full
#print axioms MF01.FourBoundary.power16_norm_distances
LEAN
"$LEAN_BIN/lean" --trust=0 -DwarningAsError=true "$BUILD/Audit.lean" | tee "$BUILD/logs/final-audit.log"
python3 - "$BUILD/logs" <<'PY'
import pathlib,re,sys
logs=pathlib.Path(sys.argv[1]); allowed={'propext','Classical.choice','Quot.sound'}
reported=0
for p in logs.glob('*.log'):
 for l in p.read_text().splitlines():
  if 'depends on axioms:' not in l: continue
  m=re.search(r'\[(.*?)\]',l)
  assert m, l
  assert set(s.strip() for s in m.group(1).split(',') if s.strip()) <= allowed,l
  reported+=1
for module in ['MF01.FourBoundary.original_FOUR_full','MF01.FourBoundary.power16_norm_distances']:
 assert module in (logs/'final-audit.log').read_text()
print('Standard-axiom reports:',reported)
PY
echo 'PASS: all 59 local sources and independent module kernel replays.'
