from pathlib import Path
from sympy import *
from itertools import combinations
from functools import reduce
f=Path(__file__).resolve().with_name('mf517-double-early-geometric-poles.py')
__file__=str(f);s=f.read_text();exec(s[:s.index('for key,reg in regs:\n    for label')])
OJ=P(h*x**9+k*x**5+J*x);QoJ,ZoJ=(-OJ*Q0).div(D)
Zmix=(-OJ*Qe-E*QoJ-V*Q0).rem(D)
T0={p:0,r:1,J:1}
L=[Ze.nth(6)+2*a*Z0.nth(8)]+[Zmix.nth(n)-(10*a*h*Z0.nth(8) if n==3 else 0) for n in (11,7,3)]
F=[expand(z.subs(T0,simultaneous=True).subs(h,3+6*b*k)) for z in L]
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
 return expand(ans.subs(T0,simultaneous=True).subs(h,3+6*b*k))
W=[lead(n,j) for n,j in [(17,(1,1)),(18,(0,1)),(23,(1,2)),(19,(1,2)),(15,(1,2))]]

from flint import fmpz_mpoly_ctx
M,C=linear_eq_to_matrix(F,(a,l,i,v))
assert all(z==0 for z in C)
assert all(Poly(z,a,l,i,v).total_degree()<=1 and z.subs({a:0,l:0,i:0,v:0},simultaneous=True)==0 for z in W[2:4])
delta=factor(M.det());print('low homogeneous determinant',delta,flush=True)
N=M.adjugate()
G0=fmpz_mpoly_ctx.get(('b','k'))
def cv(g):
 p0=Poly(g,b,k,domain=QQ).clear_denoms(convert=True)[1]
 return G0.from_dict({m:int(c) for m,c in p0.terms()})
def res(g,h):
 Z=cv(g).resultant(cv(h),'k')
 assert all(j==0 for (i,j) in Z.to_dict())
 return Poly.from_dict({(i,):int(c) for (i,j),c in Z.to_dict().items()},b,domain=ZZ)
Q0=None
for j in range(4):
    ps=[expand(z.subs(dict(zip((a,l,i,v),N[:,j])),simultaneous=True)) for z in W[2:4]]
    P0=expand(ps[0].coeff(q)*ps[1].subs(q,0)-ps[1].coeff(q)*ps[0].subs(q,0))
    assert P0
    c0=res(delta,P0)
    assert not c0.is_zero
    Q0=c0 if Q0 is None else Q0.gcd(c0)
    print('exact resultant',j,'running b gcd degree',Q0.degree(),flush=True)
u=symbols('u')
P0=967680*u**4-1915200*u**3+1316176*u*u-1063572*u+1521
assert Q0.monic()==Poly(P0.subs(u,b*b)**2,b,domain=QQ).monic()
assert Poly(P0,u,domain=QQ).is_irreducible
print('intrinsic b^2/r^3 satisfies irreducible quartic, no assumption of kernel rank 3',flush=True)
print('MF25_TIED_D11_RUNIT_FEEDBACK_WALL_EVEN_COMPLETE_668_OK')
