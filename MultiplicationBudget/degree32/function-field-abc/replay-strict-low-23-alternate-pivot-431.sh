#!/usr/bin/env bash
set -euo pipefail
r=$(cd "$(dirname "$0")" && pwd)
w=$(mktemp -d /tmp/mf431-proof.XXXXXX)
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
I0=p2(I1)
Rp=R2.gens[1]
Qd=80*Ap*NH
Qn=C0
guard=Ap*D*NH
assert expand(diff[19]+2*((62*a+3*l)*q-30*a+3*l)*Hh+6*(a*q+a+l)*Kh-2*(q-1)*Vh)==0
assert expand(Dhi[19]-U*(-3*a**3+Q(9,2)*a**3*q+Q(3,4)*a**2*l))==0
G=-2*((62*Ap+3*lp)*Qn+(-30*Ap+3*lp)*Qd)*NH-6*(Ap*Qn+(Ap+lp)*Qd)*NK+2*(Qn-Qd)*NV+D*(-3*Ap**3*Qd+9*Ap**3*Qn/2+3*Ap**2*lp*Qd/4)
G1=sat(G,guard*(lp+2*Ap))
assert G1
p0=Poly(G1.as_expr(),b,r,domain=QQ)
print('397 regular H19 guard-saturated degree',p0.total_degree(),p0.degree(b),p0.degree(r),flush=True)
# Build exact main regular numerators without affine-inhomogeneous shortcuts.
# E18 is linear in t, of degree at most three in q.
assert expand(E18-(a*(10-72*q+120*q*q+6*t-64*q**3+6*q*r)+l*(-15+36*q-20*q*q+3*t)-2*i*q))==0
Tn=-(Ap*(10*Qd**3-72*Qn*Qd**2+120*Qn**2*Qd-64*Qn**3+6*Rp*Qn*Qd**2)+lp*(-15*Qd**3+36*Qn*Qd**2-20*Qn**2*Qd)-2*I0*Qn*Qd**2)
Td=(6*Ap+3*lp)*Qd**3
V0=[row.copy() for row in B]
for j in range(4):V0[j][2]=-rhs[j]
NJ=det(V0)
# Inspect denominator charts at every degree-one residue packet.
from sympy import Rational
def md(v,p0=23):
 y=Rational(v);return int(y.p)*pow(int(y.q),-1,p0)%p0
def at(G,x,y):
 return sum(md(c)*pow(x,i,23)*pow(y,j,23) for (i,j),c in G.items())%23
C19=-2*(62*Ap+3*lp)*NH-6*Ap*NK+2*NV+9*Ap**3*D/2
B19=(60*Ap-6*lp)*NH-6*(Ap+lp)*NK-2*NV+D*(-3*Ap**3+3*Ap**2*lp/4)
assert G==C19*Qn+B19*Qd
from sympy.polys.agca.extensions import MonogenicFiniteExtension
from math import prod
import json
x0=symbols('x')
import os; pdata=Path(os.environ['MF_ODD_PACKETS_431'])
def poly_ev(P,sub,K):
 PP=Poly(P,*sub.keys(),domain=QQ)
 return sum((K.convert(md(c))*prod(sub[e]**j for e,j in zip(sub,ex))
            for ex,c in PP.terms()),K.zero)
closed=[]; opened=[]
for ind,(deg0,lst,mult,bst) in enumerate(json.loads(pdata.read_text()),1):
 f=Poly.from_list(lst,x0,modulus=23)
 assert f.is_irreducible and f.degree()==deg0
 K=MonogenicFiniteExtension(f)
 rr=K.generator;bb=K.convert(sympify(bst,locals={'x':x0}))
 bp=[bb**j for j in range(80)];rp=[rr**j for j in range(80)]
 def pe(P):return sum((K.convert(md(c))*bp[i]*rp[j] for (i,j),c in P.items()),K.zero)
 av,lv,iv,dd,hh,kk,jj,vv,cc,nn,qn=map(pe,(Ap,lp,I0,D,NH,NK,NJ,NV,C19,B19,Qn))
 gs=(av,dd,hh,2*av+lv,cc)
 if not (av and dd and (2*av+lv) and cc):
  opened.append(ind)
  print('431 unresolved pivot supply packet',ind,deg0,[bool(x) for x in gs],flush=True)
  continue
 qu=-nn/cc
 V={a:av,l:lv,i:iv,b:bb,r:rr,q:qu,t:K.zero,Hh:hh/dd,Kh:kk/dd,Jh:jj/dd,Vh:vv/dd,U:K.one}
 V[t]=-poly_ev(E18,V,K)/(3*(2*av+lv))
 hz=poly_ev(diff[17]+Dhi[17],V,K)
 if hz:
  closed.append(ind)
  print('431 alternate H19 pivot excludes packet',ind,deg0,flush=True)
 else:
  opened.append(ind)
  print('431 alternate pivot has zero H17 packet',ind,deg0,flush=True)
print('431 closed',closed,'open',opened,flush=True)
PY
MF_ODD_PACKETS_431="$r/mf427-odd-packets.json" timeout 160 nice -n 19 python -u a0low.py
