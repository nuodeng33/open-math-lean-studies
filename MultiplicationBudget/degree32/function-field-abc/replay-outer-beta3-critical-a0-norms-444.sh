#!/usr/bin/env bash
set -euo pipefail
r=$(cd "$(dirname "$0")" && pwd)
w=$(mktemp -d /tmp/mf448-proof.XXXXXX)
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
# Critical a=0, early-rank-two. Keep b,r,i variable, no cubic specialization.
Da,Ea,Fa=symbols('Delta0 Deltaq Deltaq2')
phase0={a:0,l:1,U:1}
K0=-2*Hh+(-Fa+3*Ea-3*Da/2)/6
V0=3*Hh-Ea/2
lows=(Hmix*Matrix([Hh,Kh,Jh,Vh])+Matrix(Dlo)+dm*cf).subs(phase0,simultaneous=True)
ls=[expand(f.subs({Kh:K0,Vh:V0,dm:Da},simultaneous=True)) for f in lows]
vs=(Hh,Jh,Da,Ea,Fa)
assert all(Poly(f,*vs).total_degree()<=1 for f in ls)
# The two early equations linear in i at a=0,l=1.
ea=[expand(z.subs(phase0,simultaneous=True)) for z in (e6,e10)]
print('441 early linear i rows',ea,flush=True)
A0=expand(nv[0])
print('441 early rank2 a=0 chart',factor(A0),flush=True)
# Keep H,J,Delta and eliminate K,V,t without dividing q or Delta.
phase={a:0,l:1,U:1}
wt=expand((E18.subs(phase)-3*t).expand()/(-3))
assert not wt.has(t,dm)
K1=-2*Hh+dm*(-q*q+3*q-Q(3,2))/6
V1=3*Hh-dm*q/2
subs={Kh:K1,Vh:V1,t:wt}
ys=[expand(o.subs(phase,simultaneous=True).subs(subs,simultaneous=True))
    for o in pp]
assert ys[5]==ys[6]==ys[7]==0
es=ys[:5]+[ys[8]]
X=(Hh,Jh,dm)
assert all(Poly(z,*X).total_degree()<=1 for z in es)
F=Matrix(es).jacobian(X).row_join(Matrix([z.subs(dict.fromkeys(X,0)) for z in es]))
tests=list(combinations(range(6),4))
# Compute universal exact determinant degree; these expressions are only in b,r,i,q.
from itertools import permutations
def bound(M):
 L=[]
 for pp0 in permutations(range(4)):
  pts=[M[j,pp0[j]] for j in range(4)]
  if all(pts):L.append(sum(Poly(f,q).degree() for f in pts))
 return max(L) if L else -1
bounds=[bound(F[list(j),:]) for j in tests]
print('442 determinant formal degree ceilings',bounds,flush=True)
assert Poly(A0,b,r,domain=QQ).is_irreducible
from itertools import product
def ev0(f,p0):
 y=Q(f);return int(y.p)*pow(int(y.q),-1,p0)%p0
def red(z,p):return Poly.from_dict({a:ev0(c,p) for a,c in Poly(z,q,domain=QQ).terms()},(q,),modulus=p)
# Work integrally on the quadratic early curve in the variable sk=(r+1)b.
# All operations are fraction-free over QQ[r]; no spurious inversions in
# q-resultants or norm descent.
from sympy.polys.agca.extensions import MonogenicFiniteExtension
from sympy.polys.rings import ring
sk=symbols("scaled_b")
tr=2*r*r+2*r/3
nm=-(r+1)*A0.subs(b,0)/12
Psk=expand(sk**2-tr*sk+nm)
assert expand(-12*Psk.subs(sk,(r+1)*b)-(r+1)*A0)==0
K=MonogenicFiniteExtension(Poly(Psk,sk,domain=QQ.poly_ring(r)))
s0=K.generator;rp=K.convert(r);h0=1+rp
inn=6*s0+h0*(3*rp*rp-12*rp+5)
idd=2*s0+h0*(-6*rp+4)
Rq,Qv=ring((q,),K)
fd=[Poly(f,b,r,i,q,domain=QQ) for f in F]
bb=max(p.degree(b) for p in fd);ii=max(p.degree(i) for p in fd)
def vK(P):
 out=Rq.zero
 for (j,k,l,m),c in P.terms():
  v=K.convert(c)*s0**j*h0**(bb-j)*rp**k*inn**l*idd**(ii-l)
  if v:out+=Rq.ground_new(v)*Qv**m
 return out
GG=[vK(f) for f in fd]
FF=[GG[j:j+4] for j in range(0,len(GG),4)]
def det(A,zero,one):
 n=len(A);dp={0:one}
 for row in A:
  nxt={}
  for mask,v in dp.items():
   for j,c in enumerate(row):
    if (mask>>j)&1 or not c:continue
    v0=v*c
    if (mask>>(j+1)).bit_count()%2:v0=-v0
    key=mask|1<<j
    nxt[key]=nxt.get(key,zero)+v0
  dp={k:v for k,v in nxt.items() if v}
 return dp.get((1<<n)-1,zero)
which=[(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,3,4),(0,1,3,5),(0,2,3,4)]
fs=[det([FF[j] for j in ids],Rq.zero,Rq.one) for ids in which]
print('444 exact fraction-free q degrees',[f.degree() for f in fs],flush=True)
def rs(f,g):
 m,n=f.degree(),g.degree()
 def row(p,k,D):
  return [K.zero]*k+[p.get((j,),K.zero) for j in range(D,-1,-1)]+[K.zero]*(m+n-k-D-1)
 return det([row(f,k,m) for k in range(n)]+[row(g,k,n) for k in range(m)],K.zero,K.one)
def N(z):
 p=Poly(z.as_expr(),sk,domain=QQ.poly_ring(r))
 A=p.nth(0);B=p.nth(1)
 return Poly(expand(A*A+tr*A*B+nm*B*B),r,domain=QQ)
guards=Poly((r+1)*(3*r*r+6*r-7),r,domain=QQ)
def sat(G):
 assert G
 while not (F0:=G.gcd(guards)).is_ground:G=G.exquo(F0)
 return G
print('444 cleared scale',bb,ii,'norm i pivot factors',
      [(str(p.as_expr()),e) for p,e in N(idd).factor_list()[1]],flush=True)
G=Poly(0,r,domain=QQ)
Rout=[]
for n,f in enumerate(fs[1:],1):
 z=rs(fs[0],f)
 if not z:continue
 val=sat(N(z))
 G=G.gcd(val)
 Rout.append([str(c) for c in val.all_coeffs()])
 print('444 norm and cumulative degrees',n,val.degree(),G.degree(),flush=True)
 if G.is_ground:break
assert G
print('444 candidate r factor degrees',[(p.degree(),e) for p,e in G.factor_list()[1]],flush=True)
import json, os
Path(os.environ['MF_A0_NORMS_448']).write_text(json.dumps([Rout,[str(c) for c in G.all_coeffs()]]))
PY
MF_A0_NORMS_448="${MF_A0_NORMS_448:-$PWD/mf444-a0-rank2-norms.json}" timeout 150 nice -n 19 python -u a0low.py
