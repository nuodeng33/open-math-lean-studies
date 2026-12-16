#!/usr/bin/env bash
set -euo pipefail
root=$(cd -- "$(dirname -- "$0")" && pwd)
cd "$root"
case "${1:-}" in ''|--preflight) ;; *) printf 'usage: MATHLIB_DIR=/path/to/mathlib4 bash replay.sh [--preflight]\n' >&2; exit 2;; esac
if (( $# > 1 )); then exit 2; fi
: "${MATHLIB_DIR:?point MATHLIB_DIR at an existing exact prebuilt Mathlib checkout}"
mathlib=$(cd -- "$MATHLIB_DIR" && pwd)
sha256sum -c SHA256SUMS
lean --version | grep -Eq '^Lean \(version 4\.24\.0([, ]|$)'
test "$(git -C "$mathlib" rev-parse HEAD)" = "$(cat mathlib.commit)"
cmp -- mathlib-lake-manifest.json "$mathlib/lake-manifest.json"
python3 - "$mathlib" <<'PY'
import hashlib,json,pathlib,subprocess,sys
root=pathlib.Path(sys.argv[1])
for p in json.loads(pathlib.Path("mathlib-lake-manifest.json").read_text())["packages"]:
    pkg=root/".lake"/"packages"/p["name"]
    rev=subprocess.check_output(["git","-C",str(pkg),"rev-parse","HEAD"],text=True).strip()
    assert rev==p["rev"], (pkg, rev, p["rev"])
for k,h in json.loads(pathlib.Path("donor-source-git.json").read_text()).items():
    b=(pathlib.Path("lean")/k).read_bytes()
    assert hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()==h, k
PY
case "${1:-}" in --preflight) echo "Lock and manifest verified; no Lean compilation requested."; exit 0;; esac
build=$(mktemp -d "${TMPDIR:-/tmp}/ie28-proof.XXXXXXXX")
trap 'rm -r -- "$build"' EXIT
export LEAN_PATH="$build:$mathlib/.lake/build/lib/lean"
while IFS= read -r dep; do
  test -d "$mathlib/.lake/packages/$dep/.lake/build/lib/lean"
  export LEAN_PATH="$LEAN_PATH:$mathlib/.lake/packages/$dep/.lake/build/lib/lean"
done < <(python3 -c 'import json; print("\n".join(x["name"] for x in json.load(open("mathlib-lake-manifest.json"))["packages"]))')
[[ ${IE28_MIN_FREE_KB:-1800000} =~ ^[0-9]+$ ]]
cd "$root/lean"
while IFS= read -r mod; do
  case "$mod" in RhoChecks[0-3]|AnchorData9|AnchorData10)
    if [[ -r /proc/meminfo ]] && (( $(awk '/^MemAvailable:/{print $2}' /proc/meminfo) < ${IE28_MIN_FREE_KB:-1800000} )); then
      printf 'Not enough free RAM to replay %s safely. Free memory or use a guarded isolated host.\n' "$mod" >&2
      exit 1
    fi;;
  esac
  printf '\n==> %s\n' "$mod"
  lean -j1 --trust=0 -o "$build/$mod.olean" "$mod.lean" | tee "$build/$mod.log"
done < "$root/REPLAY.txt"
for endpoint in twelve_node_obstruction theorem_one; do
  grep -Fx "'IE28.$endpoint' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/IE28TheoremOne.log"
done
printf 'PASS: IE28.theorem_one and the twelve-node seed rebuilt with the pinned Lean kernel.\n'
