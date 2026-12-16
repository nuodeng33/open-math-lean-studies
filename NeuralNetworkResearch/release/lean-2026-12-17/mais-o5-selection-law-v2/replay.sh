#!/usr/bin/env bash
set -euo pipefail
base=$(dirname "$(realpath -- "$0")")
if (( $# != 2 )); then
  printf 'Usage: %s /absolute/path/to/pinned/mathlib4 /new/fresh/output\n' "$0" >&2
  exit 64
fi
mathlib=$(realpath -- "$1")
out=$(realpath -m -- "$2")
if [ -e "$out" ]; then
  echo "Require a new output directory for independent replay: $out" >&2
  exit 64
fi
case "$out" in "$base"|"$base"/*) echo 'Keep build outputs outside the source package' >&2; exit 64;; esac
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS=2 LAKE_ARTIFACT_CACHE=false
test "$(git -C "$mathlib" rev-parse HEAD)" = 31ce06eaadf4a200c0e1407c5f10953cf606b8f8
cmp -- "$base/mathlib-lake-manifest.json" "$mathlib/lake-manifest.json"
cd "$base"
lean --version | tee /dev/stderr | grep -q 'version 4.37.0-rc1.*0b77e12952ad'
sha256sum --quiet -c SOURCE-SHA256
m_path=$(cd "$mathlib" && lake env printenv LEAN_PATH)
test -n "$m_path"
mkdir -p -- "$out"/{donor,o5,logs/donor,logs/o5}
run_layer() {
  local layer=$1
  shift
  local mod rel obj log n=0
  while IFS= read -r mod; do
    rel=${mod//.//}
    obj=$out/$layer/$rel.olean
    log=$out/logs/$layer/$mod.log
    mkdir -p -- "$(dirname "$obj")"
    if ! lean --trust=0 -j2 "$@" --root="$base/$layer/src" -o "$obj" "$base/$layer/src/$rel.lean" >"$log" 2>&1; then
      cat "$log"
      echo "LEAN FAILED: $layer:$mod" >&2
      exit 61
    fi
    if grep -Eq 'sorryAx|declaration uses .sorry.|(^|[[:space:]])error:' "$log"; then
      cat "$log"
      echo "UNVERIFIED: $layer:$mod" >&2
      exit 62
    fi
    test -s "$obj"
    n=$((n+1))
    printf '%s %3s OK %s\n' "$layer" "$n" "$mod"
  done < "$base/$layer/modules.order"
  test "$n" = "$(wc -l < "$base/$layer/modules.order")"
}
export LEAN_PATH="$out/donor:$m_path"
run_layer donor -DautoImplicit=false -DrelaxedAutoImplicit=false -DElab.async=false
export LEAN_PATH="$out/o5:$out/donor:$m_path"
run_layer o5
python3 - "$out" <<'PY'
import pathlib, re, sys
out=pathlib.Path(sys.argv[1])
wanted={
 'donor/PinnedDonorCheck': [
    'Transformer.Landscape.Lojasiewicz.analytic_gradient_inequality',
    'exactEuclideanAnalyticSlope',
 ],
 'o5/O5NativeUnconditionalEndpoints': [
    'MAIS.O5Native.original_relu_selection',
    'MAIS.O5Native.original_square_selection',
 ],
 'o5/O5OriginalEdgeCases': [
    'MAIS.O5OriginalEdgeCases.trivial_group_law',
    'MAIS.O5OriginalEdgeCases.catalog_degree_charTwo',
    'MAIS.O5OriginalEdgeCases.prescribed_positive_cutoff_examples',
 ],
 'o5/O5OriginalStatements': [
    'MAIS.O5OriginalStatements.original_relu_terminal',
    'MAIS.O5OriginalStatements.original_relu_normalized_terminal',
    'MAIS.O5OriginalStatements.original_square_normalized_terminal',
    'MAIS.O5OriginalStatements.original_relu_ae_key_stabilization',
    'MAIS.O5OriginalStatements.original_relu_empty_bounds_all_times',
 ],
 'o5/O5ExactCutoff': ['MAIS.O5Regular.SL2_F512_finite_cutoff_law'],
 'o5/O5RankMClass': ['MAIS.O5Regular.grouped_physical_rankM_bound'],
}
standard={'propext','Classical.choice','Quot.sound'}
for file,names in wanted.items():
    s=(out/'logs'/(file+'.log')).read_text()
    ars=dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]",s,re.S))
    for k in names:
        assert k in ars, (file,k,'missing axiom report')
        a=set(re.split(r'\s*,\s*',ars[k].strip()))-{''}
        assert a <= standard, (file,k,a)
        print(k+': '+', '.join(sorted(a)))
print('O5_FULL_NATIVE_REPLAY_PASS')
PY
