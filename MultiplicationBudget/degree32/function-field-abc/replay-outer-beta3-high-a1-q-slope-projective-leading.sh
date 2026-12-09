#!/usr/bin/env bash
set -euo pipefail
r=$(cd "$(dirname "$0")" && pwd)
w=$(mktemp -d /tmp/mf288-leading.XXXXXX)
trap 'rm -rf "$w"' EXIT
name=outer-beta3-high-a1-q-nonzero-affine-mod10009
for f in $(grep '^for f in ' "$r/replay-$name.sh"|sed 's/^for f in //;s/; do$//'); do
  sed "s@/tmp/mf25-@$w/mf25-@g" "$r/$f" >"$w/$f"
done
cd "$w"
python mf25-resonance-original-leading-rows.py
sed '/^from math import prod/,$d' "$name.py" > charzero.py
cat >>charzero.py <<'PY'
import json
def lead_b(F):
    return Poly(sum(c*r**j for (i,j),c in F.terms() if i==F.degree(b)),r,domain=QQ)
def lead_r(F):
    return Poly(sum(c*b**i for (i,j),c in F.terms() if j==F.degree(r)),b,domain=QQ)
def analyze(label,func):
    a,c,h,g=map(func,(Zn,Wn,T,guard))
    d=a.gcd(c).gcd(h).monic()
    print('288',label,'exact boundary gcd',d.as_expr(),flush=True)
    while (dg:=d.gcd(g)).degree()>0: d=d.exquo(dg)
    print('288',label,'outside guard:',d.factor_list(),flush=True)
    return {s:[str(x) for x in F.all_coeffs()] for s,F in zip(('z','w','h17','guard','openGCD'),(a,c,h,g,d))}
data={'b-infinity':analyze('at b infinity',lead_b),'r-infinity':analyze('at r infinity',lead_r)}
Path('mf288-replayed-leading.json').write_text(json.dumps(data))
PY
timeout 340 nice -n 19 python -u charzero.py
cmp "$r/outer-beta3-high-a1-q-slope-projective-leading.json" mf288-replayed-leading.json
python "$r/outer-beta3-high-a1-q-slope-projective-leading.py"
