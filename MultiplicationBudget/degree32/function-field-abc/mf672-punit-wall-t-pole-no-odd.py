#!/usr/bin/env python3
"""Exact parity certificate for bounded q and a t pole on the tied p-unit wall."""
from pathlib import Path
from sympy import *
from itertools import combinations
from functools import reduce
f=Path(__file__).resolve().with_name('mf517-double-early-geometric-poles.py')
__file__=str(f);s=f.read_text();exec(s[:s.index('for key,reg in regs:\n    for label')])
OJ=P(h*x**9+k*x**5+J*x);QoJ,ZoJ=(-OJ*Q0).div(D)
Zmix=(-OJ*Qe-E*QoJ-V*Q0).rem(D)
T0={p:1,J:1}
L=[Ze.nth(6)+2*a*Z0.nth(8)]+[Zmix.nth(n)-(10*a*h*Z0.nth(8) if n==3 else 0) for n in (11,7,3)]
F=[expand(z.subs(T0,simultaneous=True)) for z in L]
V0={d[j]:c for j,c in {2:(a,0,1),3:(h,1,1),4:(p,0,0),6:(l,0,1),7:(k,1,1),8:(r,0,0),9:(v,1,2),10:(i,0,1),11:(J,1,1),12:(b,0,0)}.items()}
V0.update({Y[j]:(symbols('Y'+str(j)),j,0) for j in range(2,13)})
def lead(n,m):
 G=Poly(H[n].subs(d[5],D7exact),q,t);ans=0
 if n in (19,23):assert set(G.monoms())=={(1,0),(0,0)}
 for (i0,j0),cc in G.terms():
    S0=0
    for ex,co in Poly(cc,*V0).terms():
        x0,x1=[sum(w[ii+1]*l0 for w,l0 in zip(V0.values(),ex)) for ii in range(2)]
        Z=[x0-m[0],x0-m[0]+2*(x1-m[1])]
        assert min(Z)>=0
        if not any(Z):
            for w,l0 in zip(V0.values(),ex):co*=w[0]**l0
            S0+=co
    ans+=S0*q**i0*t**j0
 return expand(ans.subs(T0,simultaneous=True))
W=[lead(n,j) for n,j in [(17,(1,1)),(18,(0,1)),(23,(1,2)),(19,(1,2)),(15,(1,2))]]


print('wall true H17,H18 t slopes',W[0].coeff(t),W[1].coeff(t),flush=True)
assert W[0].coeff(t)==3*(2*h+k) and W[1].coeff(t)==3*(2*a+l)
assert expand(W[2].coeff(q)+80*a*h)==0
R5=expand((ZoJ.nth(5)+2*h*Z0.nth(8)).subs(T0,simultaneous=True))
KH=R5.subs(k,-2*h).expand()
AA,CC=KH.coeff(h),KH.subs(h,0)
print('wall t-pole h pivot bidegrees',Poly(AA,r,b).degree_list(),Poly(CC,r,b).degree_list(),flush=True)
Z=[cancel(z.subs({k:-2*h,l:-2*a},simultaneous=True).subs(h,-CC/AA)) for z in F]
M,C=linear_eq_to_matrix(Z,(a,i,v))
from flint import fmpz_mpoly_ctx
FF=fmpz_mpoly_ctx.get(('r','b'))
def po(z):return Poly(cancel(z).as_numer_denom()[0],r,b,domain=QQ)
def cv(f):
 P0=f.clear_denoms(convert=True)[1]
 return FF.from_dict({ms:int(c) for ms,c in P0.terms()})
def rp(a0,b0):
 z=cv(a0).resultant(cv(b0),'b')
 assert all(j==0 for _,j in z.to_dict())
 return Poly.from_dict({(i,):int(c) for (i,j),c in z.to_dict().items()},r,domain=ZZ)
def sat(z,D):
 while (dg:=z.gcd(D)).total_degree()>0:z=z.exquo(dg)
 return z
Y0=po(AA)
Z0=[sat(pol,Y0) for js in combinations(range(4),3) if not (pol:=po(M[list(js),:].det())).is_zero]
R1=rp(po(AA),po(CC))
print('wall t-only pole h pivot singular r factors',[(g.degree(),m) for g,m in factor_list(R1)[1]],flush=True)
R0=None
for x0,y0 in combinations(Z0,2):
 r0=rp(x0,y0)
 if r0.is_zero:continue
 R0=r0 if R0 is None else R0.gcd(r0)
 print('wall t-only pole regular r factors from true low',[(g.degree(),m) for g,m in factor_list(R0)[1]],flush=True)
from sympy.polys.rings import ring
from functools import reduce
K0=next(z for z,m in factor_list(R1)[1] if z.degree()==3)
print('wall t-pole singular r factor',K0.as_expr(),flush=True)
print('wall t-pole regular odd r factors',[z.as_expr() for z,m in factor_list(R0)[1] if z.degree()%2],flush=True)
assert all(z.monic()==K0.monic() for Q0 in (R0,R1) for z,m in factor_list(Q0)[1] if z.degree()%2)
K=QQ.alg_field_from_poly(K0.monic(),alias='theta')
RB,bb=ring(b,K)
def spec(f):
 if not isinstance(f,Poly):f=Poly(f,r,b,domain=QQ)
 C={}
 for (i,j),co in f.terms():C[(j,)]=C.get((j,),K.zero)+K.convert(co)*K.unit**i
 return RB.from_dict(C)
D=spec(Y0)
B1=D.gcd(spec(CC))
assert K0.monic()==Poly(4*r**3-3*r**2+2*r-1,r,domain=QQ).monic()
assert sorted(z.degree() for z,m in factor_list(R0)[1])==[3,20]
assert sorted(z.degree() for z,m in factor_list(R1)[1])==[3]
assert B1.degree()==1
print('wall t-pole singular consistent b gcd',B1.degree(),B1.as_expr(),flush=True)
B0=reduce(lambda A,B:A.gcd(B), map(spec,Z0))
while (gg:=B0.gcd(D)).degree()>0:B0=B0.exquo(gg)
assert B0.degree()==0
print('wall t-pole regular b gcd after pivot',B0.degree(),B0.as_expr(),flush=True)
if B1.degree()==1:
 beta=-B1[(0,)]/B1.LC
 # Keep h free and no h-pivot division.
 X1=[expand(z.subs({k:-2*h,l:-2*a},simultaneous=True)) for z in F]
 MM,CC0=linear_eq_to_matrix(X1,(a,i,v))
 assert not any(CC0)
 def as_h(f):
  L={}
  for (i,j,k),co in Poly(f,r,b,h,domain=QQ).terms():L[(k,)]=L.get((k,),K.zero)+K.convert(co)*K.unit**i*beta**j
  return RB.from_dict(L)
 V1=[as_h(MM[list(js),:].det()) for js in combinations(range(4),3)]
 G=reduce(lambda A,B:A.gcd(B), V1)
 print('wall t-pole singular actual low h gcd',G.degree(),G.as_expr(),flush=True)
 H0=Poly.from_dict(G.to_dict(),h,domain=K)
 assert H0.degree()==2 and H0.is_irreducible
 print('wall t-pole singular h factor degrees',[(g.degree(),m) for g,m in H0.factor_list()[1]],flush=True)
print('MF25_TIED_D11_P_UNIT_WALL_T_POLE_NO_ODD_672_OK',flush=True)
