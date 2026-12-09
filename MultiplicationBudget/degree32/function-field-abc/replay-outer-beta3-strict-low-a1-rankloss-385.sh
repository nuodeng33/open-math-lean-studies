#!/usr/bin/env bash
set -euo pipefail
r=$(cd "$(dirname "$0")" && pwd)
w=$(mktemp -d /tmp/mf385-proof.XXXXXX)
trap 'rm -rf "$w"' EXIT
name=outer-beta3-high-a1-q-nonzero-affine-mod10009
for f in $(grep '^for f in ' "$r/replay-$name.sh"|sed 's/^for f in //;s/; do$//'); do
  sed "s@/tmp/mf25-@$w/mf25-@g" "$r/$f" >"$w/$f"
done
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
from sympy import groebner
F0={a:1,i:0,b:rb0,U:1}
field=QQ.alg_field_from_poly(Poly(P3r,r,domain=QQ),alias='rrr')
alpha=field.ext.as_expr()
def ev(z0):return expand(cmod(expand(z0.subs(F0,simultaneous=True))).subs(r,alpha,simultaneous=True))
ss=Dlo; difh=Dhi
from itertools import permutations
from sympy import invert
fld=field.frac_field(l)
pr=fld.one.numer.ring
L=pr.gens[0]
def pin(u):
 v=fld.from_sympy(u)
 assert v.denom.degree()==0
 return v.numer.quo_ground(v.denom.LC)
def det(VV):
 ans=pr.zero
 for pp in permutations(range(len(VV))):
  w=pr.one
  for j,k0 in enumerate(pp):w*=VV[j][k0]
  ans+=(-1)**sum(a0>b0 for j,a0 in enumerate(pp) for b0 in pp[j+1:])*w
 return ans
def sat(G,F):
 assert G
 while G.degree():
  DD=G.gcd(F)
  if DD.degree()==0:return G.monic()
  G=G.exquo(DD)
 return pr.one
M=[[pin(ev(q0)) for q0 in rr0] for rr0 in Hmix.tolist()]
rhs=[pin(-ev(z0)) for z0 in ss]
D=det(M)
assert D.degree()==2
nums=[]
for col in range(4):
 N=[rr0.copy() for rr0 in M]
 for j in range(4):N[j][col]=rhs[j]
 nums.append(det(N))
ch=dict(zip((Hh,Kh,Jh,Vh),[(v,D) for v in nums]))
hpolys=[ev(f) for f in (E18,diff[23]+difh[23],diff[19]+difh[19],
      diff[17]+difh[17],diff[15]-U*E18/2+difh[15])]
def evalpoly(Z,subs,mod=None):
 def red(w): return w if mod is None else w.rem(mod)
 var=tuple(subs)
 P=Poly(Z,*var,domain=fld)
 m=[max(0,P.degree(t0)) for t0 in var]
 den=[subs[t0][1] for t0 in var]
 num=[subs[t0][0] for t0 in var]
 denom=pr.one
 for v,j in zip(den,m): denom=red(denom*v**j)
 tot=pr.zero
 for ex,c in P.rep.terms():
  assert c.denom.degree()==0
  w=c.numer.quo_ground(c.denom.LC)
  for j,k0 in enumerate(ex):
   if k0:w=red(w*num[j]**k0)
   if m[j]-k0:w=red(w*den[j]**(m[j]-k0))
  tot=red(tot+w)
 return tot,denom
F23=hpolys[1].subs(q,0)
cs={w:pin(F23.coeff(w)) for w in ch}
B0=F23.subs(dict.fromkeys(ch,0))
assert expand(F23-B0-sum(w*F23.coeff(w) for w in ch))==0
c0=pin(B0)*D+sum(cs[w]*nn for w,nn in zip(ch,nums))
g1= -80*nums[0]
assert expand(hpolys[1]-F23+80*Hh*q)==0
assert sat(g1.gcd(c0),D)==pr.one
print('386 strict-low a1 cubic H=0 excluded by exact polynomial Cramer data',flush=True)
vQ=(-c0,g1)
H19,H19D=evalpoly(hpolys[2],{**ch,q:vQ})
guard=D*g1*(L+2)
F=sat(H19,guard)
print('386 univariate H19 guard-saturated degree',F.degree(),flush=True)
if F.degree():
 assert H19D.gcd(F).degree()==0
 TC,TD=evalpoly(hpolys[0].subs(t,0),{q:vQ},F)
 Tpair=(-TC,(3*TD*(L+2)).rem(F))
 assert Tpair[1].gcd(F).degree()==0
 v0,_=evalpoly(hpolys[3],{**ch,q:vQ,t:Tpair},F)
 v1,_=evalpoly(hpolys[4],{**ch,q:vQ,t:Tpair},F)
 DG=F.gcd(v0).gcd(v1)
 print('386 bounded remainder gcd degree',DG.degree(),flush=True)
 assert DG.degree()==0
print('385 a1 rank-loss cubic regular and H=0 closed',flush=True)
# Solve the remaining l=-2 case over the original cubic field with no q or t divisions.
F0[l]=-2
specialrows=list(Hmix*Matrix([Hh,Kh,Jh,Vh])+Matrix(ss))+[
    diff[17]+difh[17],diff[23]+difh[23],diff[19]+difh[19],diff[15]-U*E18/2+difh[15],E18]
GG=groebner([ev(w) for w in specialrows],Hh,Kh,Jh,Vh,t,q,domain=field)
assert list(GG)==[1]
print('385 a1 rank-loss cubic l=-2 exact basis [1]',flush=True)

PY
timeout 150 nice -n 19 python -u a0low.py
