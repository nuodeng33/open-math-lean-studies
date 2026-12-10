from pathlib import Path
from sympy import *
f=Path(__file__).resolve().with_name('mf517-double-early-geometric-poles.py')
__file__=str(f)
s=f.read_text();exec(s[:s.index('for key,reg in regs:\n    for label')])
OJ=P(h*x**9+k*x**5+J*x)
QoJ,ZoJ=(-OJ*Q0).div(D)
QooJ,ZooJ=(-OJ*QoJ).div(D)
ZoooJ=(-OJ*QooJ).rem(D)
Rj=[ZoJ.nth(5)+2*h*Z0.nth(8),ZoJ.nth(9),ZooJ.nth(6)]+[ZoooJ.nth(j)+c*v for j,c in zip((11,7,3),Bv)]

from flint import fmpz_mpoly_ctx
from functools import reduce
from itertools import combinations
FF=fmpz_mpoly_ctx.get(('r','b'))
Z=[expand(z.subs({p:1,J:1},simultaneous=True)) for z in Rj]
N,C=linear_eq_to_matrix(Z[:2],(h,k))
det=expand(N.det()); hs,ks=map(expand,N.adjugate()*C)
def ZZxy(z):
    P0=Poly(z,r,b,domain=QQ).clear_denoms(convert=True)[1]
    return FF.from_dict({u:int(c) for u,c in P0.terms()})
def Rb(x,y):
    R0=ZZxy(x).resultant(ZZxy(y),'b')
    assert all(j==0 for (i,j) in R0.to_dict())
    return Poly.from_dict({(i,):int(c) for (i,j),c in R0.to_dict().items()},r,domain=ZZ)
G_sing=reduce(lambda a,b:a.gcd(b),[Rb(det,hs),Rb(det,ks)])
H=[cancel(z.subs({h:hs/det,k:ks/det},simultaneous=True)) for z in Z[2:]]
Q0=H[0].as_numer_denom()[0]
A=[cancel(z.diff(v)) for z in H[1:]]
C=[z.subs(v,0) for z in H[1:]]
M=[cancel(A[i]*C[j]-A[j]*C[i]).as_numer_denom()[0] for i,j in combinations(range(3),2)]
P=Poly(Q0,r,b,domain=QQ)
D1=Poly(det,r,b,domain=QQ)
while (g:=P.gcd(D1)).total_degree()>0:P=P.exquo(g)
G=None
for j,F in enumerate(M):
    F=Poly(F,r,b,domain=QQ)
    while (g:=F.gcd(D1)).total_degree()>0:F=F.exquo(g)
    print('new numerator degrees',P.total_degree(),F.total_degree(),flush=True)
    S0=Rb(P.as_expr(),F.as_expr())
    if S0.is_zero:continue
    G=S0.primitive()[1] if G is None else G.gcd(S0)
    print('regular q-free r resultant GCD deg',G.degree(),flush=True)
from sympy.polys.rings import ring
Rps=[3*r**3-6*r*r+9*r-4,12*r**6-48*r**5+95*r**4-104*r**3+78*r*r-36*r+7]
H=[cancel(z.subs({h:hs/det,k:ks/det},simultaneous=True)) for z in Z[2:]]
Q0=H[0].as_numer_denom()[0]
A=[cancel(z.diff(v)) for z in H[1:]]
C=[z.subs(v,0) for z in H[1:]]
Ma=[cancel(A[i]*C[j]-A[j]*C[i]).as_numer_denom()[0] for i,j in combinations(range(3),2)]
P3,P6=[Poly(f,r,domain=QQ) for f in Rps]
assert P3.is_irreducible and P6.is_irreducible
assert G_sing.monic()==(P3**2*P6).monic()
assert G.monic()==(P3**6*P6**6).monic()
print('both exact resultants give only the displayed cubic and sextic r fields')
for q0 in Rps:
 Q=QQ.alg_field_from_poly(Poly(q0,r).monic(),alias='theta')
 R,z0=ring(b,Q)
 alpha=Q.unit
 def spec(g):
  F=Poly(g,b,r,domain=QQ)
  C={}
  for (b0,r0),z in F.terms():
   C[(b0,)]=C.get((b0,),Q.zero)+Q.convert(z)*alpha**r0
  return R.from_dict({u:v for u,v in C.items() if v})
 E=spec(det)
 R0=reduce(lambda a,b:a.gcd(b),[spec(z) for z in [Q0,*Ma]])
 print('r field degree',Poly(q0,r).degree(),'regular b gcd deg',R0.degree(),flush=True)
 while (g:=R0.gcd(E)).degree()>0:R0=R0.exquo(g)
 assert R0.degree()==0
 print('regular b chart excluded for r field degree',Poly(q0,r).degree(),flush=True)
 g=reduce(lambda a,b:a.gcd(b),[E,spec(hs),spec(ks)])
 print('singular b compatibility is linear',Poly(q0,r).degree(),flush=True)
 assert g.degree()==1
 if g.degree()==1:
     beta=-(g.to_dict()[(0,)])/g.LC if (0,) in g else Q.zero
     print('exact b relation',Q.to_sympy(beta),flush=True)

     # The same ring generator is now the unsolved odd amplitude.
     def lift(F0,env):
       ks0=tuple(env)
       out=R.zero
       for ms0,cf in Poly(F0,*ks0,domain=QQ).terms():
         t0=R(Q.convert(cf))
         for s0,u0 in zip(ks0,ms0):
            if u0:t0*=env[s0]**u0
         out+=t0
       return out
     base0={r:R(alpha),b:R(beta)}
     rr0=[(lift(F0.coeff(h),base0),lift(F0.coeff(k),base0),lift(F0.subs({h:0,k:0},simultaneous=True),base0)) for F0 in Z[:2]]
     if Poly(q0,r).degree()==3:
       assert not any(x0 or y0 for x0,y0,c0 in rr0)
       assert any(c0 for x0,y0,c0 in rr0)
       print('rank-zero cubic b chart has a nonzero original constant',flush=True)
       continue
     xx,yy,cc=next((x0,y0,c0) for x0,y0,c0 in rr0 if x0 or y0)
     if xx:
       hh=-(yy*z0+cc).quo_ground(xx.LC);kk=z0
     else:
       hh=z0;kk=-(xx*z0+cc).quo_ground(yy.LC)
     assert all(not (x0*hh+y0*kk+c0) for x0,y0,c0 in rr0)
     b0=dict(base0,h=1) if False else {**base0,h:hh,k:kk}
     Qv=lift(Z[2],b0)
     Av=[lift(f0.coeff(v),b0) for f0 in Z[3:]]
     Cv=[lift(f0.subs(v,0),b0) for f0 in Z[3:]]
     assert any(Av)
     m2=[Av[i]*Cv[j]-Av[j]*Cv[i] for i,j in combinations(range(3),2)]
     Gx=reduce(lambda a,b:a.gcd(b),[Qv,*m2])
     assert Gx.degree()==0
     print('rank-one sextic b chart has a unit actual-low polynomial gcd',flush=True)
print('MF25_TIED_D11_REVERSE_ALL_SUPPORTS_CLOSED_662_OK',flush=True)
