#!/usr/bin/env bash
set -euo pipefail
d=$(cd "$(dirname "$0")" && pwd)
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
python "$d/mf473-projection-input.py" "$d/critical-a1-resultants-exact-458.json.gz" >"$t/input"
gzip -dc "$d/critical-a1-23-projection-polys-473.txt.gz" >"$t/expected"
c++ -O3 -std=c++17 "$d/mf467-additive-resultants-f23.cpp" -o "$t/proj"
"$t/proj" <"$t/input" >"$t/output"
cmp "$t/expected" "$t/output"
python "$d/mf470-scalar-projection-verifier.py" "$t/input" "$t/output"
c++ -O3 -std=c++17 "$d/mf470-f23-gcd-radical.cpp" -o "$t/gcd"
"$t/gcd" <"$t/output" >"$t/gcd.out"
"$t/gcd" rad <"$t/gcd.out" >"$t/rad"
gzip -dc "$d/critical-a1-23-projection-radical-473.txt.gz" | cmp - "$t/rad"
python "$d/mf473-projection-factor.py" "$t/rad" "$t/odd-r.json"
if [[ ${1:-} != "" ]]; then cp "$t/odd-r.json" "$1"; fi
