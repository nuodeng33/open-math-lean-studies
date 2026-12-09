#!/usr/bin/env bash
set -euo pipefail
r=$(cd "$(dirname "$0")" && pwd)
w=$(mktemp -d /tmp/mf390-proof.XXXXXX)
trap 'rm -rf "$w"' EXIT
name=outer-beta3-high-a1-q-nonzero-affine-mod10009
for f in $(grep '^for f in ' "$r/replay-$name.sh"|sed 's/^for f in //;s/; do$//'); do
  sed "s@/tmp/mf25-@$w/mf25-@g" "$r/$f" >"$w/$f"
done
export MF390_REFERENCE="$r/strict-low-singular-projection127-388.json"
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
D=sat(det(B),Ap)
print('387 low determinant total/b degree',max(map(sum,D)),D.degree(Br),flush=True)
PX=Poly(D.as_expr(),b,r,domain=QQ)
print('387 D factors',[(f.total_degree(),e) for f,e in PX.factor_list()[1]],flush=True)
# Scout simple residues of the live degree-127 projection.
from sympy import Rational, fraction
u0=symbols('u0')
K0=[Hh,Kh,Jh,Vh]
import os,json
from pathlib import Path
ref=os.getenv("MF390_REFERENCE","/tmp/mf387-low-singular-127.json")
G127=Poly.from_list([Rational(x) for x in json.loads(Path(ref).read_text())],r,domain=QQ)
assert G127.degree()==127
Xv=tuple(K0)
for n0 in (23,19):
 F=Poly(expand((diff[n0]+Dhi[n0]).subs({a:1,U:1},simultaneous=True)),q,*Xv)
 for ex,cc in F.terms():
  assert ex[0]<=1 and sum(ex[1:])<=1
print('390 original high degrees: H23 and H19 are q-affine and correction-affine',flush=True)
CC=[]
for col in range(4):
 z0=[w.copy() for w in B]
 for jj in range(4):z0[jj][col]=rhs[jj]
 CC.append(det(z0).as_expr())
def cast(x,p0):
 z0=Rational(x)
 return int(z0.p)*pow(int(z0.q),-1,p0)%p0
def fp(z, var, p0):
 return Poly.from_dict({m:cast(c,p0) for m,c in Poly(z,*var,domain=QQ).terms()},var,modulus=p0)
pp,rr0=17,2
assert cast(G127.LC(),pp)
gp=fp(G127.as_expr(),(r,),pp)
assert gp.degree()==127 and gp.eval(rr0)==0 and gp.diff().eval(rr0)!=0
for expr0 in [D.as_expr(),*CC,A1,L1,I1,*list(Hmix),*Dlo,
              diff[23]+Dhi[23],diff[19]+Dhi[19]]:
 expr0=expand(expr0)
 for cc in Poly(expr0,*sorted(expr0.free_symbols,key=str),domain=QQ).coeffs() if expr0.free_symbols else [expr0]:
  cast(cc,pp)
bf=fp(D.as_expr().subs(r,rr0),(b,),pp)
assert bf.degree()==PX.degree(b)==8
u=bf
for x0 in CC:u=u.gcd(fp(x0.subs(r,rr0),(b,),pp))
assert u.monic()==Poly(b-5,b,modulus=pp)
bv=5
cfg0={b:bv,r:rr0}
av,lv,iv=[cast(f.subs(cfg0),pp) for f in (A1,L1,I1)]
assert av
lv=lv*pow(av,-1,pp)%pp;iv=iv*pow(av,-1,pp)%pp
cfg={**cfg0,a:1,l:lv,i:iv,U:1}
mat0=Matrix.hstack(Hmix, -Matrix(Dlo)).subs(cfg,simultaneous=True)
mat=[[cast(v,pp) for v in row] for row in mat0.tolist()]
k0=0;piv=[];indices=list(range(4))
for col in range(4):
 pivot=next((j for j in range(k0,4) if mat[j][col]),None)
 if pivot is None:continue
 mat[k0],mat[pivot]=mat[pivot],mat[k0]
 indices[k0],indices[pivot]=indices[pivot],indices[k0]
 zinv=pow(mat[k0][col],-1,pp);mat[k0]=[x*zinv%pp for x in mat[k0]]
 for j in range(4):
  if j==k0:continue
  fac0=mat[j][col]
  mat[j]=[(x-fac0*y)%pp for x,y in zip(mat[j],mat[k0])]
 k0+=1;piv.append(col)
assert piv==[0,1,2] and not any(mat[-1])
pivot=cast(mat0.extract(indices[:3],[0,1,2]).det(),pp)
assert pivot
print('390 arithmetic residue p,r,b,A,l,i,pivot',pp,rr0,bv,av,lv,iv,pivot,flush=True)
uvals={K0[3]:u0}
for j,col in enumerate(piv):uvals[K0[col]]=mat[j][-1]-mat[j][3]*u0
def Pp(x,var=(u0,)):return fp(expand(x),var,pp)
g23=expand((diff[23]+Dhi[23]).subs(cfg,simultaneous=True).subs(uvals,simultaneous=True))
qa=Pp(g23.subs(q,0));qb=Pp(g23.coeff(q))
assert qb.degree()==1 and qa.gcd(qb).degree()==0
g19=expand((diff[19]+Dhi[19]).subs(cfg,simultaneous=True).subs(uvals,simultaneous=True))
qrest1=Pp(g19.coeff(q)); qrest0=Pp(g19.subs(q,0))
F=qrest0*qb-qrest1*qa
assert F.degree()==2 and F.is_irreducible and F.gcd(qb).degree()==0
print('390 H23 numerator and slope',qa.as_expr(),qb.as_expr(),flush=True)
print('390 cleared H19 irreducible quadratic mod 17',F.as_expr(),flush=True)
print('390 MF25_ODD127_INERT_COMPLETION_CERTIFICATE_OK',flush=True)
PY
timeout 100 nice -n 19 python -u a0low.py
