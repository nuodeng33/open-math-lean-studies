#!/usr/bin/env bash
set -euo pipefail
r=$(cd "$(dirname "$0")" && pwd)
w=$(mktemp -d /tmp/mf451-proof.XXXXXX)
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
# Equality e=2/3: strict mixed sources plus all fifth-order frozen sources.
# Derive the latter on each high polynomial; use exact window exponents.
frozen={**wB,d[2]:0,d[6]:0,d[10]:0}
delta=(7*Y[2]*Y[3]-8*Y[5])/12
target={23:q,19:2*q-Q(3,2),15:4*q**3-10*q*q+10*q-Q(7,2)+3*t/2}
for row in target:
 P=expand((H[row]-(Y[3]*H[18]/2 if row==15 else 0)).subs(d[5],D7exact).subs(frozen,simultaneous=True))
 res=0
 for powers,coef in Poly(P,*conv).terms():
  if sum(conv[z][1]*m for z,m in zip(conv,powers))==5:
   for z,m in zip(conv,powers):coef*=z**m
   res+=coef
 assert expand(res.subs(d[4],1)-delta*target[row])==0
# Verify independently that the two source terms add to *all* the
# exact critical weight (and that the H17 source receives no frozen term).
for row,ww in [(17,13),(23,15),(19,15),(15,15)]:
 P=expand((H[row]-(Y[3]*H[18]/2 if row==15 else 0)).subs(d[5],D7exact).subs(wB,simultaneous=True))
 res=0
 for powers,coef in Poly(P,*conv).terms():
  w=tuple(sum(conv[z][j]*m for z,m in zip(conv,powers)) for j in (1,2))
  assert 3*w[0]+2*w[1]>=ww
  if 3*w[0]+2*w[1]==ww:
   for z,m in zip(conv,powers):coef*=conv[z][0]**m
   res+=coef
 diff0=expand(res.subs(p,1)-Dhi[row]-delta.subs({w:r0[0] for w,r0 in conv.items()},simultaneous=True)*target.get(row,0))
 assert diff0==0,(row,diff0)
print('405 exact critical high source adds mixed and frozen parts',flush=True)
B0={a:0,l:0,i:0,p:1,h:3*U/8,k:U/4,J0:r*U/8,v:0,u:F/3-7*A*U/24}
assert expand((expr(lo[9])+V['nu']*expr(R10)).subs(B0,simultaneous=True))==0
print('405 exact leading untilted R9 baseline vanishes',flush=True)
base=Matrix([expand(z.subs(B0,simultaneous=True)) for z in
 [expr(lo[5]),expr(lo[3])-U*expr(lo[6])/8,expr(lo[7])-U*expr(R10)/4,expr(lo[11])]])
cf=base.subs({A:0,F:-Q(3,2)})
assert cf[0]==0
assert (base-(7*A*U-8*F)/12*cf).applyfunc(expand)==Matrix.zeros(4,1)
dm=symbols('critical_delta')
F0={a:0,l:1,i:0,b:rb0,U:1}
K=QQ.alg_field_from_poly(Poly(P3r,r,domain=QQ),alias='r0')
a0=K.ext.as_expr()
def v0(z):return expand(cmod(expand(z.subs(F0,simultaneous=True))).subs(r,a0,simultaneous=True))
pp=list(Hmix*Matrix([Hh,Kh,Jh,Vh])+Matrix(Dlo)+dm*cf)
pp += [diff[17]+Dhi[17],E18]
pp += [diff[n]+Dhi[n]+dm*target[n]-(U*E18/2 if n==15 else 0) for n in (23,19,15)]
# Homogeneous rescaling in the early even vector, including Delta.
c0=symbols('critical_scale')
sc={a:c0*a,l:c0*l,i:c0*i,Hh:c0**2*Hh,Kh:c0**2*Kh,Jh:c0**2*Jh,Vh:c0**3*Vh,dm:c0**3*dm}
for f0,degree0 in zip(pp,(2,3,3,3,2,1,3,3,3)):
 assert expand(f0.subs(sc,simultaneous=True)-c0**degree0*f0)==0
print('405 critical sources and defects share legitimate homogeneous scaling',flush=True)
# Critical a=1,l=-2 in the full early rank-two chart. No D division.
phase={a:1,l:-2,U:1}
W=(Hmix*Matrix([Hh,Kh,Jh,Vh])+Matrix(Dlo)+dm*cf)
W=list(W)+[diff[j]+Dhi[j]+dm*target[j] for j in (23,19)]
W=[expand(z.subs(phase,simultaneous=True)) for z in W]
assert all(not z.has(t) for z in W)
V=(Hh,Kh,Jh,Vh,dm)
assert all(Poly(z,*V).total_degree()<=1 for z in W)
F=Matrix(W).jacobian(V).row_join(Matrix([z.subs(dict.fromkeys(V,0)) for z in W]))
eq=expand(E18.subs(phase,simultaneous=True))
assert not eq.has(t) and Poly(eq,q).degree()==3
A0=expand(nv[1]+2*nv[0])
ea=[expand(z.subs(phase,simultaneous=True)) for z in (e6,e10)]
di=2*b-6*r+4
assert expand(ea[1].coeff(i)-di)==0
ni=-ea[1].subs(i,0)
print('449 exact early special-phase curve',factor(A0),flush=True)
from sympy.polys.agca.extensions import MonogenicFiniteExtension
from sympy.polys.rings import ring
K=MonogenicFiniteExtension(Poly(A0,b,domain=QQ.poly_ring(r)).monic())
bb=K.generator;rr=K.convert(r)
def pev(P):
 val=K.zero
 for (a,b),c in Poly(P,globals()['b'],r,domain=QQ).terms():val+=K.convert(c)*bb**a*rr**b
 return val
dn=pev(di);nn=pev(ni)
Vq,Qv=ring((q,),K)
FX=[Poly(s,b,r,i,q,domain=QQ) for s in [*F,eq]]
power=max(s.degree(i) for s in FX)
def vv(p):
 out=Vq.zero
 for (j,k,n,m),c in p.terms():
  z=K.convert(c)*bb**j*rr**k*nn**n*dn**(power-n)
  out+=Vq.ground_new(z)*Qv**m
 return out
F0=[vv(z) for z in FX]
M0=[F0[j:j+6] for j in range(0,36,6)]
def dt(A,zero,one):
 dp={0:one}
 for row in A:
  nxt={}
  for mask,v in dp.items():
   for j,c in enumerate(row):
    if mask>>j&1 or not c:continue
    k=mask|1<<j;z=v*c
    if (mask>>(j+1)).bit_count()%2:z=-z
    nxt[k]=nxt.get(k,zero)+z
  dp={k:v for k,v in nxt.items() if v}
 return dp.get((1<<len(A))-1,zero)
G=dt(M0,Vq.zero,Vq.one)
E=F0[-1]
assert G and E
print('449 exact q degrees',G.degree(),E.degree(),flush=True)
def rs(f,g):
 m,n=f.degree(),g.degree()
 def row(p,k,D):
  return [K.zero]*k+[p.get((j,),K.zero) for j in range(D,-1,-1)]+[K.zero]*(m+n-k-D-1)
 return dt([row(f,k,m) for k in range(n)]+[row(g,k,n) for k in range(m)],K.zero,K.one)
N0=rs(G,E).as_expr()
assert N0
P0=Poly(resultant(N0,A0,b),r,domain=QQ)
assert P0
guards=Poly(resultant(di,A0,b),r,domain=QQ)
print('449 i-pivot norm factors',[(str(z.as_expr()),k) for z,k in guards.factor_list()[1]],flush=True)
while not (d0:=P0.gcd(guards)).is_ground:P0=P0.exquo(d0)
zout=P0.factor_list()[1]
print('449 norm candidate factor degrees',[(f.degree(),e) for f,e in zout],flush=True)
b0=Q(2,5);r0=Q(4,5)
assert expand(ea[1].subs(b,3*r-2)-40*r+32)==0
I0=-ea[0].subs({b:b0,r:r0,i:0})/ea[0].coeff(i).subs({b:b0,r:r0})
oo={b:b0,r:r0,i:I0}
assert all(z.subs(oo)==0 for z in ea)
Ga=Poly(F.subs(oo).det(method='domain-ge'),q,domain=QQ)
Ea=Poly(eq.subs(oo),q,domain=QQ)
print('449 exceptional i-pivot exact q gcd',Ga.gcd(Ea).as_expr(),flush=True)
import json, os
Path(os.environ['MF_MINUS2_NORM_451']).write_text(json.dumps([str(c) for c in P0.all_coeffs()]))
PY
MF_MINUS2_NORM_451="${MF_MINUS2_NORM_451:-$r/mf449-critical-a1-minus2-norm.json}" timeout 140 nice -n 19 python -u a0low.py
