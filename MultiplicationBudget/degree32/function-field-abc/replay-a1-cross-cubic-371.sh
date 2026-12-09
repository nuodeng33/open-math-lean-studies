#!/usr/bin/env bash
set -euo pipefail
r=$(cd "$(dirname "$0")" && pwd)
w=$(mktemp -d /tmp/mf370-cubic.XXXXXX)
trap 'rm -rf "$w"' EXIT
name=outer-beta3-high-a1-q-nonzero-affine-mod10009
for f in $(grep '^for f in ' "$r/replay-$name.sh"|sed 's/^for f in //;s/; do$//'); do
  sed "s@/tmp/mf25-@$w/mf25-@g" "$r/$f" >"$w/$f"
done
cd "$w"
python mf25-resonance-original-leading-rows.py
cat > cubic.py <<'PY'
from pathlib import Path
exec(Path('outer-beta3-early-even-punit-high-unit-pivot.py').read_text())
from sympy import CRootOf
rho=CRootOf(P3r,r,0)
P=lambda z0:Poly(z0.subs(r,rho) if hasattr(z0,'subs') else z0,l,extension=rho)
M=Hmix.subs({a:1,i:0,b:rb0},simultaneous=True).applyfunc(cmod)
v=src.subs(b,rb0).applyfunc(cmod)
D=P(cmod(M.det(method='domain-ge')))
def num(j):
 A0=M.copy();A0[:,j]=-v
 return P(cmod(A0.det(method='domain-ge')))
Nh,Nk,Nj,Nv=map(num,range(4))
L=P(l); S=D-80*Nh
Qn=-((36-6*L)*Nh-6*Nk+2*Nv)
Qd=S
Tn=-10*Qd**3+72*Qn*Qd**2-120*Qn**2*Qd+64*Qn**3-6*P(r)*Qn*Qd**2+L*(15*Qd**3-36*Qn*Qd**2+20*Qn**2*Qd)
Td=3*(2+L)*Qd**3
Z=S*Qn*(3*Qd-Qn)+((96-12*L)*Nh-6*(2+L)*Nk-Q(3,2)*D)*Qd**2
W=Q(5,2)*S*(Qn-Qd)*(2*Qn-Qd)*Td+Tn*Qd*(24*((L-1)*Nh+Nk)*Qd+Q(3,2)*(D*Qd-S*Qn))
guard=D*S*(L+2)
def sat(F,G):
 while not F.is_zero:
    h=F.gcd(G)
    if h.degree()==0:return F.monic()
    F=F.exquo(h)
 return F
print("370 cubic -2 D,S nonzero",bool(D.eval(-2)),bool(S.eval(-2)),flush=True)
Z,W=sat(Z,guard),sat(W,guard)
G=Z.gcd(W)
print('370 cubic D degree',D.degree(),'Z,W degrees',Z.degree(),W.degree(),'gcd degree',G.degree(),flush=True)
HG=sat(S.gcd(D+40*Nk).gcd(80*Nv-(3*L-24)*D),D*(L+2))
print('370 exact cubic H-pinned compatibility degree',HG.degree(),flush=True)
assert G.degree()==0 and HG.degree()==0
PY
timeout 125 nice -n 19 python -u cubic.py
