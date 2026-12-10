#!/usr/bin/env python3
"""Exact original-row and intrinsic residue parity certificate for section 669."""
from pathlib import Path
from sympy import *
from flint import fmpz_mpoly_ctx
f=Path(__file__).resolve().with_name('mf517-double-early-geometric-poles.py')
__file__=str(f);s=f.read_text();exec(s[:s.index('for key,reg in regs:\n    for label')])
OJ=P(h*x**9+k*x**5+J*x);QoJ,ZoJ=(-OJ*Q0).div(D)
Zmix=(-OJ*Qe-E*QoJ-V*Q0).rem(D)
norm={p:1,J:1}
LL=[expand(z.subs(norm,simultaneous=True)) for z in (ZoJ.nth(5)+2*h*Z0.nth(8),ZoJ.nth(9))]
M,C=linear_eq_to_matrix(LL,(h,k))
D0=expand(M.det());hh,kk=(cancel(z/D0) for z in M.adjugate()*C)
S={**norm,h:hh,k:kk}
low=[Ze.nth(6)+2*a*Z0.nth(8),Zmix.nth(11),Zmix.nth(7),Zmix.nth(3)-10*a*h*Z0.nth(8)]
A0=[expand(z.subs(norm,simultaneous=True)) for z in low]
F,C=linear_eq_to_matrix(A0,(a,l,i,v))
F=F.applyfunc(lambda z:cancel(z.subs({h:hh,k:kk},simultaneous=True))*D0).applyfunc(cancel)
assert all(z.is_polynomial(r,b) for z in F)
D=Poly(F.det(),r,b,domain=QQ)
den=Poly(D0,r,b,domain=QQ)
while (prune:=D.gcd(den)).total_degree()>0:D=D.exquo(prune)
print('guarded exact low rank poly degree',D.total_degree(),flush=True)
data={2:(a,0,0,1),3:(h,0,1,0),4:(p,0,0,0),6:(l,0,0,1),7:(k,0,1,0),
       8:(r,0,0,0),9:(v,0,1,1),10:(i,0,0,1),11:(J,0,1,0),12:(b,0,0,0)}
weights={d[n]:v0 for n,v0 in data.items()}
weights.update({Y[n]:(symbols('Y'+str(n)),n,0,0) for n in range(2,13)})
def get(n):
 G=Poly(H[n].subs(d[5],D7exact),q,t);ans=0
 assert set(G.monoms())=={(1,0),(0,0)}
 for (i0,j0),cc in G.terms():
  A=0
  for powers,co in Poly(cc,*weights).terms():
    c,s0,e0=[sum(w[kk+1]*nn for w,nn in zip(weights.values(),powers)) for kk in range(3)]
    ws=[c+(s0-1)*jj+(e0-1)*ee for jj,ee in [(0,0),(1,0),(3,2),(1,2)]]
    assert min(ws)>=0
    if not any(ws):
        for w,nn in zip(weights.values(),powers):co*=w[0]**nn
        A+=co
  ans+=A*q**i0*t**j0
 return expand(cancel(ans.subs(norm,simultaneous=True).subs({h:hh,k:kk},simultaneous=True))*D0).cancel().expand()
W=[get(n) for n in (23,19)]
assert all(cancel(z.subs(dict.fromkeys((a,l,i,v),0),simultaneous=True))==0 for z in W)
N=F.adjugate()
R=fmpz_mpoly_ctx.get(('r','b'))
def cv(g):
 p0=Poly(g,r,b,domain=QQ).clear_denoms(convert=True)[1]
 return R.from_dict({u:int(c) for u,c in p0.terms()})
g0=None
qs=[]
for j in range(4):
 W0=[expand(z.subs(dict(zip((a,l,i,v),N[:,j])),simultaneous=True)) for z in W]
 P0=Poly(W0[0].coeff(q)*W0[1].subs(q,0)-W0[1].coeff(q)*W0[0].subs(q,0),r,b,domain=QQ).rem(D)
 qs.append(P0)
 print('q augmented resultant degree',j,P0.total_degree(),flush=True)
 if P0.is_zero:continue
 X=cv(D.as_expr()).resultant(cv(P0.as_expr()),'b')
 if not X:continue
 assert all(k==0 for _,k in X.to_dict())
 Q=Poly.from_dict({(i,):int(c) for (i,k),c in X.to_dict().items()},r,domain=ZZ)
 g0=Q if g0 is None else g0.gcd(Q)
 print('exact r eliminant gcd degree',g0.degree(),flush=True)
assert g0 is not None
factors=factor_list(g0)[1]
degrees=[(p.degree(),e) for p,e in factors]
assert degrees==[(3,24),(4,16),(6,18),(13,2),(134,1)]
print('r factor degrees',degrees,flush=True)
from sympy.polys.rings import ring
from functools import reduce
for R0,mult in factors:
 if R0.degree()%2==0: continue
 K=QQ.alg_field_from_poly(R0.monic(),alias='theta')
 RB,bb=ring(b,K)
 def spec(z):
  C={}
  for (b0,r0),a0 in Poly(z,b,r,domain=QQ).terms():
   C[(b0,)]=C.get((b0,),K.zero)+K.convert(a0)*K.unit**r0
  return RB.from_dict(C)
 det0=spec(D.as_expr())
 print('odd r factor',R0.as_expr(),'guarded b low degree',det0.degree(),flush=True)
 assert det0
 GB=reduce(lambda A,B:A.gcd(B),[det0,*[spec(z.as_expr()) for z in qs]])
 while (prune:=GB.gcd(spec(D0))).degree()>0:GB=GB.exquo(prune)
 print('odd r factor exact b gcd degree after pivot guard',GB.degree(),flush=True)
 assert GB.degree()==0
print('MF25_P_UNIT_TIED_D11_FORWARD_PRE_FEEDBACK_NO_ODD_669_OK',flush=True)
