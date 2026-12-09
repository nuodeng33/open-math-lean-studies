#!/usr/bin/env bash
set -euo pipefail
r=$(cd "$(dirname "$0")" && pwd)
w=$(mktemp -d /tmp/mf466-proof.XXXXXX)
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
# Generic critical a=1 rank-two chart. Use all original low equations and
# never divide by the low determinant. t is eliminated only under its guard.
from itertools import combinations, permutations
from sympy.polys.rings import ring
from sympy import GF
p0=17
R,Br,Rr,Qr=ring((b,r,q),QQ)
def cc(c):
 return QQ.convert(c)
def vv(f):
 return R.from_dict(dict((ex,cc(c)) for ex,c in Poly(f,b,r,q,domain=QQ).terms()))
AP,LP,IP=[vv(x) for x in nv]
phase={a:AP,l:LP,i:IP,U:R.one}
varsP=(a,l,i,b,r,U,t,q)
def base(f,td=None,tn=None):
 p0=Poly(f,*varsP,domain=QQ)
 if td is not None: assert p0.degree(t)<=1
 tmax=int(p0.degree(t)) if f!=0 and td is not None else 0
 if td is None:assert not f.has(t)
 w=R.zero
 for pp,c in p0.terms():
  z=R.ground_new(cc(c))
  for a0,e0 in zip(varsP,pp):
   if a0==t:continue
   if e0:z*=phase.get(a0,{b:Br,r:Rr,q:Qr}.get(a0))**e0
  if td is not None:
   j=pp[6];z*=tn if j else td**tmax
  w+=z
 return w

aV=(Hh,Kh,Jh,Vh,dm)
L0=list(Hmix*Matrix([Hh,Kh,Jh,Vh])+Matrix(Dlo)+dm*cf)
H0=[diff[j]+Dhi[j]+dm*target.get(j,0)-(U*E18/2 if j==15 else 0) for j in (23,19,17,15)]
assert all(Poly(f,*aV).total_degree()<=1 for f in L0+H0)
assert not E18.has(*aV)
LC=Matrix(L0).jacobian(aV).row_join(Matrix([f.subs(dict.fromkeys(aV,0)) for f in L0]))
HC=Matrix(H0).jacobian(aV).row_join(Matrix([f.subs(dict.fromkeys(aV,0)) for f in H0]))
Td=base(E18.diff(t))
Tn=-base(E18.subs(t,0))
assert Td==3*(2*AP+LP)
B0=[[base(f) for f in row] for row in LC.tolist()]
B1=[]
for j,row in enumerate(HC.tolist()):
 # One common factor Td per row when t occurs, including entries not
 # containing t. This is required to preserve rank and determinant.
 has=any(f.has(t) for f in row)
 v=[]
 for f in row:
  z=base(f,Td,Tn) if has else base(f)
  if has and not f.has(t):z*=Td
  v.append(z)
 B1.append(v)
def d4(W):
 ss=R.zero
 for pp in permutations(range(4)):
  v=R.one
  for j,k in enumerate(pp):v*=W[j][k]
  ss+=(-1)**sum(c>d for j,c in enumerate(pp) for d in pp[j+1:])*v
 return ss
Lms={}
for j,k in combinations(range(6),2):
 B=[i for i in range(6) if i not in (j,k)]
 Lms[j,k]=(-1)**(j+k+1)*d4([[row[i] for i in B] for row in B0])
assert all(any(ld!=0 for ld in Lms.values()) for _ in [0])
print('455 original critical low Moore cofactors computed in QQ',flush=True)
F=[]
profiles=[]
for a0,b0 in combinations(range(4),2):
 P=R.zero
 for (j,k),w0 in Lms.items():P+=w0*(B1[a0][j]*B1[b0][k]-B1[a0][k]*B1[b0][j])
 assert P
 pr=[max(i+j for i,j,k in P if k==s) for s in range(P.degree(Qr)+1)]
 profiles.append(pr);F.append(P)
 print('455 exact q-coefficient total degrees',(a0,b0),pr,flush=True)
assert profiles==[[29,29,28],[29,30,29,29,28],[33,34,33,33,32],
 [29,30,30,29,29],[33,34,34,33,33],[33,34,35,34,34,33,33]]
def ceiling(f,g):
 m,n=len(f)-1,len(g)-1
 A=[[-10**5]*j+f[::-1]+[-10**5]*(n-j-1) for j in range(n)]+[[-10**5]*j+g[::-1]+[-10**5]*(m-j-1) for j in range(m)]
 dp={0:0}
 for x in A:
  nxt={}
  for m0,f0 in dp.items():
   for j,v in enumerate(x):
    if m0>>j&1 or v<0:continue
    k=m0|1<<j
    nxt[k]=max(nxt.get(k,-10**8),f0+v)
  dp=nxt
 return max(dp.values())
U,x=ring('x',GF(17))
Bp=[(4*x+8)**i for i in range(20)]
Rp=[x**j for j in range(37)]
def toline(z):
 L=[U.zero]*(z.degree(Qr)+1)
 for (i,j,k),c in z.items():
  c=Q(c);cc=int(c.p)*pow(int(c.q),-1,17)%17
  if cc:L[k]+=cc*Bp[i]*Rp[j]
 assert L[-1]
 return L
def rs(F0,W):
 C,B,A=F0;n=len(W)-1;L=U.zero;M=W[-1];s=U.one
 for f in W[-2::-1]:
  s*=A; L,M=A*M-B*L,-C*L+s*f
 return (A*M*M-B*L*M+C*L*L).exquo(A**(n+1))
G=U.zero;ds=[];ns=[]
for P,pr in zip(F[1:],profiles[1:]):
 ub=ceiling(profiles[0],pr)
 Y=rs(toline(F[0]),toline(P))
 assert Y and Y.degree()==ub
 G=G.gcd(Y)
 ds.append(ub);ns.append(G.degree())
 print('455 specialization preserves maximum degree; cumulative gcd',ub,G.degree(),flush=True)
assert ds==[174,182,175,183,242] and G.degree()==0
from hashlib import sha256
import json, os
outfile=Path(os.environ['MF466_MINORS'])
data=[]
for W in F:
 from math import lcm
 L=lcm(*(int(Q(c).q) for c in W.values()))
 assert L%17!=0
 data.append([[i,j,k,str(int(L*c))] for (i,j,k),c in W.terms()])
outfile.write_text(json.dumps(data,separators=(',',':')))
print('457 exact sparse critical input',len(outfile.read_bytes()),sha256(outfile.read_bytes()).hexdigest(),flush=True)
print('455 MF25_CRITICAL_A1_RANK2_CENTER_PROJECTION_FINITE',flush=True)
PY
timeout 150 nice -n 19 python -u a0low.py
