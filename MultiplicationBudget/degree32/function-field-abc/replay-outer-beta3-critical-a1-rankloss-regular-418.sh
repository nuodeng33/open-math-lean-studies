#!/usr/bin/env bash
set -euo pipefail
r=$(cd "$(dirname "$0")" && pwd)
w=$(mktemp -d /tmp/mf418-proof.XXXXXX)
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
F0={a:1,i:0,b:rb0,U:1}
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
# Exact linear elimination over the true cubic K. Use l,q,Delta only.
from itertools import permutations
from sympy.polys.rings import ring
R,L,Q0,U0=ring((l,q,dm),K)
def vR(f):
 return R.from_expr(v0(f))
def det(M0):
 res=R.zero
 for pp0 in permutations(range(4)):
  y=R.one
  for j,k0 in enumerate(pp0): y*=M0[j][k0]
  res+=(-1)**sum(v>w for j,v in enumerate(pp0) for w in pp0[j+1:])*y
 return res
M0=[[vR(el) for el in row] for row in Hmix.tolist()]
rhs=[-vR(e) for e in list(Matrix(Dlo)+dm*cf)]
D0=det(M0)
assert D0 and D0.degree(L)==2
ns=[]
for c in range(4):
 T=[e.copy() for e in M0]
 for j in range(4):T[j][c]=rhs[j]
 ns.append(det(T))
V=[q,t,Hh,Kh,Jh,Vh]
td=vR(E18.diff(t))
tn=-vR(E18.subs(t,0))
assert td==3*(L+2)
def num(expr0):
 P=Poly(v0(expr0),*V, domain=K[dm,l])
 N=R.zero
 e0=max(P.degree(t),0)
 e1=max(sum(mm[2:]) for mm,cc in P.terms())
 for mm,cc in P.terms():
  val=R.from_expr(cc)*Q0**mm[0]*tn**mm[1]*td**(e0-mm[1])*D0**(e1-sum(mm[2:]))
  for j,k0 in enumerate(mm[2:]):val*=ns[j]**k0
  N+=val
 return N
def sat(f,g):
 while f:
  d0=f.gcd(g)
  if d0.is_ground:return f
  f=f.exquo(d0)
 return f
eqs=[sat(num(w),D0*td) for w in (pp[4],pp[6],pp[7],pp[8])]
assert all(e and e.degree(U0)<=1 for e in eqs)
print('411 critical a1 exact reduced rows (l,q,Delta degrees)',[tuple(z.degree(v) for v in R.gens) for z in eqs],flush=True)
A1=[(z-z.compose(U0,R.zero)).exquo(U0) for z in eqs]
B1=[z.compose(U0,R.zero) for z in eqs]
B1=list(map(R,B1))
mins=[sat(A1[j]*B1[i]-A1[i]*B1[j],D0*td) for i in range(4) for j in range(i+1,4)]
mins=[m for m in mins if m]
print('411 exact critical minors (l,q degrees)',[tuple(z.degree(v) for v in (L,Q0)) for z in mins],flush=True)
# Eliminate q from the low-degree H23/H19 minor before computing any basis.
from sympy.polys.domains import PolynomialRing
Kl=K.poly_ring(l)
QL,QX=ring((q,),Kl)
RL,LL=ring((l,),K)
def touni(P):
 tab={}
 for (i,j,k),v in P.items():
  assert k==0
  tab.setdefault(j,{})[(i,)]=v
 return QL.from_dict({(j,):Kl.ring.from_dict(c) for j,c in tab.items()})
dd=RL.from_dict({(i,):c for (i,j,k),c in (D0*td).items() if not j and not k})
assert dd.degree()==3
es=list(map(touni,mins))
pivot=min(es,key=lambda e:e.degree())
assert pivot.degree()==2
g=RL.zero
for E in es:
 if E==pivot:continue
 res=pivot.resultant(E)
 v=RL.from_dict(dict(res.items()))
 if not v:continue
 v=sat(v,dd)
 g=g.gcd(v)
 print('418 exact critical resultant and gcd degrees',v.degree(),g.degree(),flush=True)
 if g.is_ground:break
assert g
if g.is_ground:
 print('418 MF25_CRITICAL_A1_RANKLOSS_REGULAR_CLOSED',flush=True)
else:
 print('418 critical surviving l factors',[(ff.degree(),n) for ff,n in g.factor_list()[1]],flush=True)
PY
timeout 160 nice -n 19 python -u a0low.py
