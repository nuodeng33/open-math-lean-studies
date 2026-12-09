#!/usr/bin/env bash
set -euo pipefail
r=$(cd "$(dirname "$0")" && pwd)
w=$(mktemp -d /tmp/mf404-proof.XXXXXX)
trap 'rm -rf "$w"' EXIT
name=outer-beta3-high-a1-q-nonzero-affine-mod10009
for f in $(grep '^for f in ' "$r/replay-$name.sh"|sed 's/^for f in //;s/; do$//'); do
  sed "s@/tmp/mf25-@$w/mf25-@g" "$r/$f" >"$w/$f"
done
export MF403_REFERENCE="$r/strict-low-H0-projection-factors-404.json" MF404_REFERENCE="$r/strict-low-singular-projection127-388.json"
cd "$w"
python mf25-resonance-original-leading-rows.py
cat >a0low.py <<'PY'
from pathlib import Path
exec(Path('outer-beta3-early-even-punit-bounded-rigidity.py').read_text())
from sympy import sympify
# Run after exact bounded-rigidity setup in the original unshifted chart.
from sympy import Poly, sympify
wB={d[3]:3*Y[3]/8,d[7]:d[4]*Y[3]/4,d[11]:d[8]*Y[3]/8,d[9]:d[6]*Y[3]/8}
Dhi={}
for row,grain in [(17,(3,2)),(23,(3,3)),(19,(3,3)),(15,(3,3))]:
    Z=expand((H[row]-(Y[3]*H[18]/2 if row==15 else 0)).subs(d[5],D7exact).subs(wB,simultaneous=True))
    total=0
    for powers, coeff in Poly(Z,*conv).terms():
        g=tuple(sum(conv[z][jj]*m for z,m in zip(conv,powers)) for jj in (1,2))
        assert all(g[0]+g[1]*s>=v for s,v in [(0,3),(Q(2,3),Q(13,3) if row==17 else 5)])
        if g==grain:
            for z,m in zip(conv,powers): coeff*=conv[z][0]**m
            total+=coeff
    Dhi[row]=expand(total.subs(p,1))
assert expand(Dhi[23]+a**3*U/2)==0
assert expand(Dhi[19]-U*(-3*a**3+Q(9,2)*a**3*q+Q(3,4)*a*a*l))==0
print('385 exact original high baseline coefficients at the strict low-e weights',flush=True)

# Exact polynomial division over the full quartic even divisor with arbitrary p,r,b.
xx=symbols('xx')
def P0(F):return Poly(F,xx)
Dq=P0(xx**12+p*xx**8+r*xx**4+b)
Eq=P0(a*xx**10+l*xx**6+i*xx**2)
Hq=P0(U*(3*xx**9+2*p*xx**5+r*xx)/8)
Tq=P0(U*(2*a*xx**7+l*xx**3)/8)
QR,QO,RB,RO=[],[],[],[]
for jj in range(4):
    QE,RE=divmod(P0(xx**32) if jj==0 else -Eq*QR[-1],Dq)
    QR.append(QE); RB.append(RE)
    SR=(P0(U*xx**29) if jj==0 else -Eq*QO[-1])-Hq*QE
    if jj:SR-=Tq*QR[-2]
    defQ,defR=divmod(SR,Dq)
    QO.append(defQ); RO.append(defR)
def row3(jj):
    return RO[jj].nth(3)+U*a*RB[jj-1].nth(8)/4-U*(RB[jj].nth(6)+2*a*RB[jj-1].nth(8))/8
def row7(jj): return RO[jj].nth(7)-U*RB[jj].nth(10)/4
def row5(jj): return RO[jj].nth(5)-U*RB[jj].nth(8)/4
assert expand(row5(0))==expand(row3(1))==expand(row7(1))==expand(RO[1].nth(11))==0
Dlo=[expand(z.subs(p,1)) for z in [row5(2),row3(3),row7(3),RO[3].nth(11)]]
# Agreement of first low linearization with exact original polynomial data.
S2={p:1,A:0,F:0}
assert expand(expr(lo['prefix']).subs(S2)-3*(u+2*a*h-a*U))==0
print('385 exact original low prefix and baseline sources via independent monic quotient',flush=True)
# Rank-two phase chart with a=1, A!=0 and vanishing original low determinant.
# Hmix is homogeneous rowwise after the fourth column's e-shift.
from itertools import permutations
from sympy import diag
scale0=symbols('scale0')
rot0={a:scale0*a,l:scale0*l,i:scale0*i}
assert (Hmix.subs(rot0,simultaneous=True)*diag(1,1,1,scale0)-
        diag(1,scale0,scale0,scale0)*Hmix).applyfunc(expand)==Matrix.zeros(4)
for idx,low0 in enumerate(Dlo):
 assert expand(low0.subs(rot0,simultaneous=True)-scale0**(2 if idx==0 else 3)*low0)==0
from sympy.polys.rings import ring
R2,Br,Rr=ring('b,r',QQ)
def p2(F):return R2.from_expr(expand(F))
A1,L1,I1=map(expand,nv)
fix0=dict(zip((a,l,i),(A1,L1,I1)))
rawM=Hmix.subs(fix0,simultaneous=True).tolist()
rawS=[f.subs(fix0,simultaneous=True).subs(U,1) for f in Dlo]
B=[[p2(g) for g in v] for v in rawM]
rhs=[p2(g) for g in rawS]
Ap=p2(A1)
def det(V):
 res=R2.zero
 for pp in permutations(range(4)):
  w=R2.one
  for j,jj in enumerate(pp):w*=V[j][jj]
  res+=(-1)**sum(v>w for j,v in enumerate(pp) for w in pp[j+1:])*w
 return res
def sat(q0,A0):
 while q0:
  gg=q0.gcd(A0)
  if gg.is_ground:break
  q0=q0.exquo(gg)
 return q0
D=det(B)
lp=p2(L1)
assert expand(diff[23]+2*(40*a*q-18*a+3*l)*Hh+6*a*Kh-2*Vh)==0
assert expand(Dhi[23]+a**3*U/2)==0
ns=[]
for col in (0,1,3):
 T=[row.copy() for row in B]
 for j in range(4):T[j][col]=-rhs[j]
 ns.append(det(T))
NH,NK,NV=ns
C0=(36*Ap-6*lp)*NH-6*Ap*NK+2*NV-Ap**3*D/2
S=Ap*D
F=sat(NH,S)
G=sat(C0,S)
assert F and G
dc=F.gcd(G)
print('391 regular-low-H=0 necessary degrees',max(map(sum,F)),max(map(sum,G)),'common',max(map(sum,dc)),flush=True)
if dc.is_ground:
 P=Poly(Poly(F.as_expr(),b,r,domain=QQ).resultant(Poly(G.as_expr(),b,r,domain=QQ)).as_expr(),r,domain=QQ)
 import json
 from pathlib import Path
 _,P=P.clear_denoms()
 P=P.primitive()[1]
 print('396 exact H=0 projection degree before factoring',P.degree(),flush=True)
 import os
 FF=[(Poly(f,r,domain=QQ),e) for f,e in json.loads(Path(os.environ['MF403_REFERENCE']).read_text())]
 assert sorted((f.degree(),e) for f,e in FF)==[(1,1),(2,1),(3,20),(6,21),(14,1),(89,1),(127,1)]
 assert all(f.is_irreducible for f,e in FF)
 product=Poly(1,r,domain=QQ)
 for f,e in FF:product*=f.monic()**e
 assert product==P.monic()
 from sympy import Rational
 Q=Poly.from_list([Rational(v) for v in json.loads(Path(os.environ['MF404_REFERENCE']).read_text())],r,domain=QQ)
 assert Q.monic()==next(f for f,e in FF if f.degree()==127).monic()
 print('396 exact H=0 projection factors',[(f.degree(),ex) for f,ex in FF],flush=True)

PY
timeout 180 nice -n 19 python -u a0low.py
