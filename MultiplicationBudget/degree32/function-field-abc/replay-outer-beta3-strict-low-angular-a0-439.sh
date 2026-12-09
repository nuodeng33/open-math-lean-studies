#!/usr/bin/env bash
set -euo pipefail
r=$(cd "$(dirname "$0")" && pwd)
w=$(mktemp -d /tmp/mf440-proof.XXXXXX)
trap 'rm -rf "$w"' EXIT
name=outer-beta3-high-a1-q-nonzero-affine-mod10009
for f in $(grep '^for f in ' "$r/replay-$name.sh"|sed 's/^for f in //;s/; do$//'); do
  sed "s@/tmp/mf25-@$w/mf25-@g" "$r/$f" >"$w/$f"
done
cd "$w"
cp "$r/mf427-odd-packets.json" "$w/"
cp "${MF_TANGENT_ROOTS_440:-$r/mf435-exact-tangent-roots.json}" "$w/mf435-exact-tangent-roots.json"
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
# At a rank-loss boundary point, divide the early cross product by r-r0
# and use its genuine differential; q,t are not assumed arithmetically integral.
from sympy.polys.agca.extensions import MonogenicFiniteExtension
from sympy import Rational
from math import prod
from itertools import permutations,combinations
from ast import literal_eval
import json
def md(v):
 y=Rational(v);return int(y.p)*pow(int(y.q),-1,23)%23
def evalp(P,sub,K):
 PP=Poly(P,*sub.keys(),domain=QQ)
 return sum((K.convert(md(c))*prod(sub[e]**j for e,j in zip(sub,ex)) for ex,c in PP.terms()),K.zero)
x=symbols('x')
packets=json.loads(Path('mf427-odd-packets.json').read_text())
tangents={int(k):v for k,v in json.loads(Path('mf435-exact-tangent-roots.json').read_bytes()).items()}
ss,aa2,Tau=symbols('epsilon arithmetic_a2 arithmetic_tau')
def initial(Z):
 vv=expand(Z.subs({a:aa2*ss**2,q:1/ss,t:Tau/ss**2},simultaneous=True))
 E={}
 for term in vv.as_ordered_terms():
  d=term.as_powers_dict().get(ss,0);E[d]=E.get(d,0)+term/ss**d
 E={d:expand(z) for d,z in E.items() if expand(z)!=0}
 n=min(E)
 return n,E[n]
W23=expand((diff[23]+Dhi[23]).subs(U,1))
W19=expand((diff[19]+Dhi[19]).subs(U,1))
W17=expand((diff[17]+Dhi[17]).subs(U,1))
W15=expand((diff[15]+Dhi[15]-U*E18/2).subs(U,1))
assert W23.coeff(q)==-80*a*Hh and Poly(W23,q).degree()==1
assert Poly(W19,q).degree()==1
assert expand(W19.coeff(q)-W23.subs(q,0)+160*a*Hh-5*a**3)==0
assert initial(W17)==(-3,-64*Hh)
assert initial(E18)==(-2,3*Tau*l-20*l)
from sympy import diag
scale00=symbols('scale_quant')
Escale={a:scale00*a,l:scale00*l,i:scale00*i}
scale={**Escale,Hh:scale00**2*Hh,Kh:scale00**2*Kh,Jh:scale00**2*Jh,Vh:scale00**3*Vh}
assert (Hmix.subs(Escale,simultaneous=True)*diag(1,1,1,scale00)
        -diag(1,scale00,scale00,scale00)*Hmix).applyfunc(expand)==Matrix.zeros(4)
assert all(expand(z.subs(Escale,simultaneous=True)-scale00**j*z)==0
   for z,j in zip(Dlo,(2,3,3,3)))
assert all(expand(z.subs(scale,simultaneous=True)-scale00**j*z)==0
 for z,j in ((W23,3),(W19,3),(W17,2),(W15,3),(E18,1)))
print('439 exact homogeneous rescaling and valuation identity verified',flush=True)
def det0(M):
 n=len(M);out=K.zero
 for oo in permutations(range(n)):
  vv=K.one
  for i,j in enumerate(oo):vv*=M[i][j]
  out+=(-1)**sum(v>w for j,v in enumerate(oo) for w in oo[j+1:])*vv
 return out
done=[]
for ii,dirs in tangents.items():
 d,cfs,_,bst=packets[ii-1];f=Poly.from_list(cfs,x,modulus=23);K=MonogenicFiniteExtension(f)
 rr=K.generator;bb=K.convert(sympify(bst,locals={'x':x}))
 K0={b:bb,r:rr}
 sl=[K.convert(sympify(w,locals={'x':x})) for w in dirs]
 for slope in sl:
  aa,ll,ii0=[evalp(e.diff(b),K0,K)*slope+evalp(e.diff(r),K0,K) for e in nv]
  sv={a:aa,l:ll,i:ii0,b:bb,r:rr,U:K.one}
  W=[[evalp(e,sv,K) for e in row] for row in Hmix.tolist()]
  D=det0(W)
  print('436 tangent',ii,str(slope),'phase',list(map(str,(aa,ll,ii0))),'D unit?',bool(D),flush=True)
  if aa:continue
  assert D and ll
  S=[-evalp(v,sv,K) for v in Dlo]
  for j,z in enumerate((Hh,Kh,Jh,Vh)):
   T=[v.copy() for v in W]
   for jj in range(4):T[jj][j]=S[jj]
   sv[z]=det0(T)/D
  print('437 low H,K,J,V',ii,[str(sv[z]) for z in (Hh,Kh,Jh,Vh)],flush=True)
  prop=[]
  for rr0 in (23,19):
   e=diff[rr0]+Dhi[rr0]
   assert not e.has(t) and Poly(e,q).degree()<=1
   prop.append((evalp(e.diff(q),sv,K),evalp(e.subs(q,0),sv,K)))
  assert sv[Hh] and not prop[1][0] and prop[1][1]
  done.append(ii)
  print('436 tangent q table',ii,[[str(z) for z in a1] for a1 in prop],flush=True)
  print('439 residual unit H,l and B19 at the a-zero direction',ii,flush=True)
assert done==[3,6,7]
print('439 MF25_A_ZERO_TANGENT_TRIPLET_CLOSED')
PY
timeout 125 nice -n 19 python -u a0low.py
