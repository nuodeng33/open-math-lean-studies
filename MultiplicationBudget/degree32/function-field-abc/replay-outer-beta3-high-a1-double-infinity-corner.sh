#!/usr/bin/env bash
set -euo pipefail
r=$(cd "$(dirname "$0")" && pwd)
w=$(mktemp -d /tmp/mf296-corner.XXXXXX)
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
from fractions import Fraction
p=10111
F={n:g for n,g in [('z',Zn),('w',Wn),('h17',T),('guard',guard)]}
def pair_list(g):
 return [(i,j,str(c)) for (i,j),c in g.terms()]
Path('mf296-exact-residuals.json').write_text(json.dumps({n:pair_list(f) for n,f in F.items()}))
def exposed(S):
 frontier={}
 for i,j in S:frontier[i]=max(j,frontier.get(i,-1))
 candidates=set()
 U=sorted(frontier.items())
 for k,(i,j) in enumerate(U):
  for x,y in U[k+1:]:
   if j>y:candidates.add(Fraction(j-y,x-i))
 def face(q):
  M=max(q*i+j for i,j in U)
  return [(i,j) for i,j in U if q*i+j==M]
 edges={q:face(q) for q in sorted(candidates) if len(face(q))>1}
 vertices={v for ff in edges.values() for v in (ff[0],ff[-1])}
 if not edges:
  vertices.add(max(U,key=lambda v: (v[0],v[1])))
 return edges,vertices
def is_unit(c):
 return int(c.numerator)%p!=0 and int(c.denominator)%p!=0
cfs={n:dict(f.terms()) for n,f in F.items()}
E={}
for n,g in F.items():
 assert all(int(c.denominator)%p!=0 for c in cfs[n].values())
 E[n],vertices=exposed(cfs[n])
 print('296 exact corner support',n,'slopes',sorted(E[n]),'vertex units all',all(is_unit(cfs[n][u]) for u in vertices),flush=True)
for lam in sorted(E['z'].keys()&E['w'].keys()&E['h17'].keys()):
 def get(n):
  points=E[n][lam]; base_i=points[0][0]
  return Poly(sum(cfs[n][i,j]*r**((i-base_i)//lam.denominator) for i,j in points),r,domain=QQ)
 z,w,h=map(get,('z','w','h17'))
 M=z.gcd(w).gcd(h).monic()
 print('296 exact corner slope',lam,'gcd factors',M.factor_list(),flush=True)
 if lam in E['guard']:print('296 exact guard corner gcd',M.gcd(get('guard')).as_expr(),flush=True)
PY
timeout 340 nice -n 19 python -u charzero.py
cmp "$r/outer-beta3-high-a1-double-infinity-corner.json" mf296-exact-residuals.json
python "$r/outer-beta3-high-a1-double-infinity-corner.py"
