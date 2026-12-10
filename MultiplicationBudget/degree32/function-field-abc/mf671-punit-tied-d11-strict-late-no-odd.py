#!/usr/bin/env python3
"""Original late tied-d11 p-unit weights, exact guard and parity certificates."""
from pathlib import Path
from itertools import combinations, permutations
from flint import fmpz_mpoly_ctx
from sympy import *
f=Path(__file__).resolve().with_name('mf517-double-early-geometric-poles.py')
__file__=str(f);s=f.read_text();exec(s[:s.index('for key,reg in regs:\n    for label')])
OJ=P(h*x**9+k*x**5+J*x)
Qoh,Zoh=(-OJ*Q0).div(D)
Zmix=(-OJ*Qe-E*Qoh-V*Q0).rem(D)
T0={p:1,J:1}
R5=expand((Zoh.nth(5)+2*h*Z0.nth(8)).subs(T0,simultaneous=True))
Fs=[Ze.nth(6)+2*a*Z0.nth(8),Ze.nth(10)]+[
    Zmix.nth(n)-(10*a*h*Z0.nth(8) if n==3 else 0) for n in (11,7,3)]
M,C=linear_eq_to_matrix([expand(z.subs(T0,simultaneous=True)) for z in Fs],(a,l,i,v))
assert C==zeros(5,1)
FF=fmpz_mpoly_ctx.get(('r','b','h','k'))
def pol(expr):return Poly(expr,r,b,h,k,domain=QQ)
def cv(f):
 f=Poly(f,r,b,h,k,domain=ZZ)
 return FF.from_dict({m:int(c) for m,c in f.terms()})
def det(A0):
 dim=A0.rows; ans=FF.constant(0)
 E=[[cv(A0[i,j]) for j in range(dim)] for i in range(dim)]
 for P in permutations(range(dim)):
  z=FF.constant((-1)**sum(P[i]>P[j] for i in range(dim) for j in range(i+1,dim)))
  for i in range(dim):z*=E[i][P[i]]
  ans+=z
 return Poly.from_dict(ans.to_dict(),r,b,h,k,domain=QQ).as_expr()
Ls=[R5]+[det(M[list(rows),:]) for rows in [(0,1,2,3),(0,1,2,4),(0,1,3,4)]]
assert all(max(sum(m) for m,c in Poly(z,h,k).terms())<=1 for z in Ls)
U,C0=linear_eq_to_matrix(Ls,(h,k))
print('strict late p-unit: low5 and three rank minors linear in (h,k), exact r,b degrees',[[Poly(z,r,b).total_degree() for z in [*U[j,:],C0[j]]] for j in range(4)],flush=True)
# All four augmented 3x3 minors are necessary, regardless of any h/k pivot.
G3=[Poly(det(U.row_join(C0)[list(rows),:]),r,b,domain=QQ) for rows in combinations(range(4),3)]
G3=[f for f in G3 if not f.is_zero]
Gg=G3[0]
for f0 in G3[1:]:Gg=Gg.gcd(f0)
assert Gg.degree_list()==(16,8) and Gg.is_irreducible
print('late p-unit augmented-minor gcd factors',[(p.degree_list(),m) for p,m in factor_list(Gg)[1]],flush=True)
G4=[f0.exquo(Gg) for f0 in G3]
S= fmpz_mpoly_ctx.get(('r','b'))
def p2(z):
 zz=z.clear_denoms(convert=True)[1]
 return S.from_dict({u:int(c) for u,c in zz.terms()})
def rp(a,b0):
 z=p2(a).resultant(p2(b0),'b')
 assert all(j==0 for _,j in z.to_dict())
 return Poly.from_dict({(i,):int(c) for (i,j),c in z.to_dict().items()},r,domain=ZZ)
g=None
for pa,pb in combinations(G4,2):
 rr=rp(pa,pb)
 if rr.is_zero:continue
 g=rr if g is None else g.gcd(rr)
 print('late p-unit r-factor degrees off common gcd',[(z.degree(),j) for z,j in factor_list(g)[1]],flush=True)

print('OFF_CURVE_LATE_GUARD_CLOSED',g.degree()==0,flush=True)
assert g.degree()==0
rows=(0,1)
V0=U[list(rows),:]
W0=C0[list(rows),:]
D0=Poly(det(V0),r,b,domain=QQ)
assert not D0.is_zero and D0.gcd(Gg).total_degree()==0
P0=rp(Gg,D0)
print('strict-late h/k pivot singular r degrees',[(z.degree(),m) for z,m in factor_list(P0)[1]],flush=True)
hn,kn=[Poly(z,r,b,domain=QQ) for z in V0.adjugate()*W0]
data={2:(a,0,0,1),3:(h,0,1,0),4:(p,0,0,0),6:(l,0,0,1),7:(k,0,1,0),
       8:(r,0,0,0),9:(v,0,1,1),10:(i,0,0,1),11:(J,0,1,0),12:(b,0,0,0)}
weights={d[n]:v0 for n,v0 in data.items()}
weights.update({Y[n]:(symbols('Y'+str(n)),n,0,0) for n in range(2,13)})
def get(n,target):
 G=Poly(H[n].subs(d[5],D7exact),q,t)
 if n in (19,23):assert set(G.monoms())=={(1,0),(0,0)}
 ans=0
 for (i0,j0),cc in G.terms():
  A=0
  for powers,co in Poly(cc,*weights).terms():
    c,s0,e0=[sum(w[kk+1]*nn for w,nn in zip(weights.values(),powers)) for kk in range(3)]
    ws=[c+(s0-target[0])*jj+(e0-target[1])*ee for jj,ee in [(1,0),(3,0),(3,2)]]
    assert min(ws)>=0,(n,powers,ws)
    if not any(ws):
        for w,nn in zip(weights.values(),powers):co*=w[0]**nn
        A+=co
  ans+=A*q**i0*t**j0
 return expand(ans.subs(T0,simultaneous=True))

T=M[0,:3].T.cross(M[1,:3].T)
assert any(T)
print('three true early even rank minors degrees', [Poly(z,r,b).total_degree() for z in T],flush=True)
GR=None
for z in T:
 if not z:continue
 Z0=rp(Gg,Poly(z,r,b,domain=QQ))
 if Z0.is_zero:continue
 GR=Z0 if GR is None else GR.gcd(Z0)
print('strict-late even rank singular r degrees', None if GR is None else [(z.degree(),m) for z,m in factor_list(GR)[1]],flush=True)
def hk(z):
 Z=Poly(z,h,k)
 assert all(sum(t0)<=1 for t0,c0 in Z.terms())
 ans=Poly(0,r,b,domain=QQ)
 for (ii,jj),c0 in Z.terms():ans+=Poly(c0,r,b,domain=QQ)*hn**ii*kn**jj*D0**(1-ii-jj)
 return ans.rem(Gg)
W=[get(n,(1,1)) for n in (19,23)]
V=[]
F0=None
for j in [2,3,4]:
 Z0=list(T*M[j,3])+[-(M[j,:3]*T)[0]]
 N0=[Poly(e,r,b,domain=QQ)*D0 for e in Z0[:3]]+[hk(Z0[-1])]
 Us=[]
 for row in W:
  for f in (row.diff(q),row.subs(q,0)):
   assert expand(f.subs(dict.fromkeys((a,l,i,v),0),simultaneous=True))==0
   assert max(sum(m) for m,c0 in Poly(f,a,l,i,v).terms())<=1
   # Keep a common first degree of denominators across the linear coefficients.
   Acc=sum((hk(f.diff(w0))*n0 for w0,n0 in zip((a,l,i,v),N0)),Poly(0,r,b,domain=QQ))
   Us.append(Acc.rem(Gg))
 C2=(Us[0]*Us[3]-Us[1]*Us[2]).rem(Gg)
 V.append(C2)
 if C2.is_zero:continue
 X0=rp(Gg,C2)
 if X0.is_zero:continue
 F0= X0 if F0 is None else F0.gcd(X0)
 print('strict-late true high q elimination r factors',[(z.degree(),j0) for z,j0 in factor_list(F0)[1]],flush=True)
from sympy.polys.rings import ring
from functools import reduce
K0=next(z for z,j0 in factor_list(F0)[1] if z.degree()==3)
assert K0.monic()==Poly(3*r**3-6*r*r+9*r-4,r,domain=QQ).monic()
print('late cubic field',K0.as_expr(),flush=True)
assert all(z.monic()==K0.monic() for Q0 in (P0,GR,F0) for z,j0 in factor_list(Q0)[1] if z.degree()%2)
K=QQ.alg_field_from_poly(K0.monic(),alias='theta')
RB,bb=ring(b,K)
def spec(f):
 if not isinstance(f,Poly):f=Poly(f,r,b,domain=QQ)
 C={}
 for (i,j),a0 in f.terms():C[(j,)]=C.get((j,),K.zero)+K.convert(a0)*K.unit**i
 return RB.from_dict(C)
C=spec(Gg);D=spec(D0)
Tg=reduce(lambda A,B:A.gcd(B),[C,*[spec(z) for z in T]])
Pg=C.gcd(D)
Qg=reduce(lambda A,B:A.gcd(B),[C,*[spec(z) for z in V]])
print('late cubic even rank deficient b',Tg.degree(),Tg.as_expr(),flush=True)
print('late cubic h/k pivot deficient b',Pg.degree(),Pg.as_expr(),flush=True)
print('late cubic high full b gcd',Qg.degree(),Qg.as_expr(),flush=True)
for guard in [D,*[spec(z) for z in T]]:
 # h/k pivot is actual imposed guard; even rank case handled separately
 if guard==D:
  while (G0:=Qg.gcd(guard)).degree()>0:Qg=Qg.exquo(G0)
  print('late cubic after h/k pivot guard',Qg.degree(),Qg.as_expr(),flush=True)
while (G0:=Qg.gcd(Tg)).degree()>0:Qg=Qg.exquo(G0)
print('late cubic after h/k pivot and even rank guards',Qg.degree(),Qg.as_expr(),flush=True)

assert Qg.degree()==0 and Tg.degree()==1 and Pg==Tg**2
beta=-Tg[(0,)]/Tg.LC
def ev(f):
 return spec(f).evaluate(bb,beta)
assert not ev(U[0,0]) and not ev(U[0,1]) and ev(C0[0])
assert K.to_sympy(ev(C0[0]))==K.to_sympy(K.unit**2+2*K.unit-K.convert(Rational(7,3)))
print('odd cubic surviving guard root cannot satisfy the true low5 row',flush=True)
print('MF25_TIED_D11_P_UNIT_STRICT_LATE_FULL_NO_ODD_671_OK',flush=True)
