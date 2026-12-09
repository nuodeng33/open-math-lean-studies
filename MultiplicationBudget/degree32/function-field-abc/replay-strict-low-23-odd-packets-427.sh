#!/usr/bin/env bash
set -euo pipefail
d=$(cd "$(dirname "$0")" && pwd)
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
c++ -O3 -std=c++17 "$d/mf427-projection-f23.cpp" -o "$t/proj"
c++ -O3 -std=c++17 "$d/mf427-univariate-f23.cpp" -o "$t/uni"
S="$d/strict-low-regular-numerators-408.json"
python "$d/mf427-projection-input.py" "$S" >"$t/input"
nice -n 19 "$t/proj" <"$t/input" >"$t/res"
"$t/uni" <"$t/res" >"$t/gcd"
"$t/uni" rad <"$t/gcd" >"$t/rad"
nice -n 19 python -u "$d/mf427-residue-packets-exact.py" "$S" "$t/rad" "$t/packets"
cmp "$t/packets" "$d/mf427-odd-packets.json"
