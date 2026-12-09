#!/usr/bin/env bash
set -euo pipefail
r=$(cd "$(dirname "$0")" && pwd)
w=$(mktemp -d /tmp/mf372-a0-cubic.XXXXXX)
trap 'rm -rf "$w"' EXIT
name=outer-beta3-high-a1-q-nonzero-affine-mod10009
for f in $(grep '^for f in ' "$r/replay-$name.sh"|sed 's/^for f in //;s/; do$//'); do
  sed "s@/tmp/mf25-@$w/mf25-@g" "$r/$f" >"$w/$f"
done
cd "$w"
python mf25-resonance-original-leading-rows.py
cat >a0.py <<'PY'
from pathlib import Path
exec(Path('outer-beta3-early-even-punit-high-unit-pivot.py').read_text())
from sympy.polys.agca.extensions import FiniteExtension
from sympy import sympify
F=FiniteExtension(Poly(P3r,r,domain=QQ))
def ev(u):return F.convert(cmod(expand(u)))
def ec(u):return u.as_expr() if hasattr(u,'as_expr') else u
print("372 general a0 HIGH23 E18",expand(high23.subs({a:0,l:1},simultaneous=True)),expand(E18.subs({a:0,l:1},simultaneous=True)),flush=True)
FIX={a:0,l:1,i:0,b:rb0}
O=Hmix.subs(FIX,simultaneous=True).applyfunc(cmod)
v=src.subs(b,rb0).applyfunc(cmod)
D=ev(O.det(method='domain-ge'))
assert D
def num(j):
 T=O.copy();T[:,j]=-v
 return ev(T.det(method='domain-ge'))/D
sol=[num(j) for j in range(4)]
m={**FIX,**{x:sympify(str(y)) for x,y in zip((Hh,Kh,Jh,Vh),sol)}}
G=Poly(expand(high23.subs(m,simultaneous=True)),q)
assert G.degree()==1 and ev(G.LC())
q0=-ev(G.nth(0))/ev(G.LC())
m[q]=sympify(str(q0))
G=Poly(expand(E18.subs(m,simultaneous=True)),t)
assert G.degree()==1 and ev(G.LC())
t0=-ev(G.nth(0))/ev(G.LC())
m[t]=sympify(str(t0))
assert all(not ev(g.subs(m,simultaneous=True)) for g in (e6,e10,high23,E18))
result=[str(ev(g.subs(m,simultaneous=True))) for g in (high17,)]
print('372 a0 cubic fixed corrections',list(map(str,sol)),'q,t',str(q0),str(t0),flush=True)
print('372 a0 cubic original three residuals',result,flush=True)
assert any(f!='0' for f in result)
PY
timeout 110 nice -n 19 python -u a0.py
