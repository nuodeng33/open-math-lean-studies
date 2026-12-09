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
from sympy import Rational,primerange
import json
from pathlib import Path
import os
candidates=[Poly(f,r,domain=QQ) for f,e in json.loads(Path(os.getenv('MF403_REFERENCE','/tmp/mf391-H0-projection-candidates.json')).read_text()) if Poly(f,r,domain=QQ).degree() in (1,89)]
def fp(expr,var,p0):
 return Poly.from_dict({m:ca(v,p0) for m,v in Poly(expr,*var,domain=QQ).terms()},var,modulus=p0)
def ca(x,p0):
 t=Rational(x);return int(t.p)*pow(int(t.q),-1,p0)%p0
hpolys=(diff[19]+Dhi[19],E18,diff[17]+Dhi[17],diff[15]-U*E18/2+Dhi[15])
assert sorted(P.degree() for P in candidates)==[1,89]
for P in candidates:
 done=False; guards=0; tested=0
 for pp in ([13] if P.degree()==1 else [23]):
  pp=int(pp)
  for raw in [F.as_expr(),G.as_expr(),D.as_expr(),A1,L1,I1,*list(Hmix),*Dlo,*hpolys]:
   for v in (Poly(raw,*sorted(raw.free_symbols,key=str),domain=QQ).coeffs() if raw.free_symbols else [raw]):
    ca(v,pp)
  if int(P.LC())%pp==0:continue
  R=fp(P.as_expr(),(r,),pp)
  for rr0 in ([1] if P.degree()==1 else [7]):
   if R.eval(rr0)!=0 or R.diff().eval(rr0)==0:continue
   X0=fp(F.as_expr().subs(r,rr0),(b,),pp);Y0=fp(G.as_expr().subs(r,rr0),(b,),pp)
   if X0.degree()!=F.degree(Br) and Y0.degree()!=G.degree(Br):continue
   W=X0.gcd(Y0)
   if W.degree()!=1:continue
   bv=-int(W.nth(0))*pow(int(W.nth(1)),-1,pp)%pp
   fr0={b:bv,r:rr0}
   av,lv,iv=[ca(v.subs(fr0),pp) for v in (A1,L1,I1)]
   if not av or not ca(D.as_expr().subs(fr0),pp):
    guards+=1
    continue
   lv=lv*pow(av,-1,pp)%pp;iv=iv*pow(av,-1,pp)%pp
   if not (lv+2)%pp:continue
   conf={**fr0,a:1,l:lv,i:iv,U:1}
   vv=Matrix.hstack(Hmix,-Matrix(Dlo)).subs(conf,simultaneous=True)
   MM=[[ca(c,pp) for c in row] for row in vv.tolist()]
   for k0 in range(4):
    p0=next(j for j in range(k0,4) if MM[j][k0])
    MM[k0],MM[p0]=MM[p0],MM[k0]
    v0=pow(MM[k0][k0],-1,pp);MM[k0]=[x*v0%pp for x in MM[k0]]
    for j in range(4):
     if j==k0:continue
     v0=MM[j][k0]
     MM[j]=[(x-v0*y)%pp for x,y in zip(MM[j],MM[k0])]
   hh0,kk0,jj0,vv0=(row[-1] for row in MM)
   assert hh0==0
   conf.update({Hh:hh0,Kh:kk0,Jh:jj0,Vh:vv0})
   E=expand(hpolys[0].subs(conf,simultaneous=True))
   m0=ca(E.coeff(q),pp)
   if not m0:continue
   q0=-ca(E.subs(q,0),pp)*pow(m0,-1,pp)%pp
   conf[q]=q0
   T=expand(hpolys[1].subs(conf,simultaneous=True))
   t0=-ca(T.subs(t,0),pp)*pow(ca(T.coeff(t),pp),-1,pp)%pp
   conf[t]=t0
   tested+=1
   outputs=[ca(e.subs(conf,simultaneous=True),pp) for e in hpolys[2:]]
   if any(outputs):
    print('398 H0 regular candidate arithmetic contradiction',P.degree(),pp,rr0,bv,q0,t0,outputs,flush=True)
    done=True;break
  if done:break
 assert done
 print('403 exact arithmetic H0 exclusion certificate',P.degree(),flush=True)
PY
timeout 150 nice -n 19 python -u a0low.py
