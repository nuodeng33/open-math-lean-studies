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

assert expand(W[2].coeff(q)+80*a*(3+6*b*k))==0
assert W[0].coeff(t)==3*k and W[1].coeff(t)==3*l
Z=F+[W[2].coeff(q),W[3].coeff(q)]
def minors(sys,vs):
    M,C=linear_eq_to_matrix(sys,vs)
    assert all(z==0 for z in C)
    return [expand(M[list(ix),:].det()) for ix in combinations(range(len(sys)),len(vs))]

s0=minors([z.subs(a,0) for z in Z],(l,i,v))
s1=minors([cancel(z.subs(k,-1/(2*b))).as_numer_denom()[0] for z in Z],(a,l,i,v))
s2=minors([z.subs({k:0,l:0},simultaneous=True) for z in F],(a,i,v))
assert Poly(reduce(gcd,s1),b,domain=QQ).monic().as_expr()==b
assert Poly(reduce(gcd,s2),b,domain=QQ).degree()==0
print('h=0 q poles and t-only poles excluded by exact univariate minor gcds',flush=True)
F=list(dict.fromkeys(z for z in s0 if z))
from sympy.polys.rings import ring as polynomial_ring,PolyElement
import sympy.polys.groebnertools as GB
ring,*vv=polynomial_ring((b,k),QQ,order='grevlex')
initial=[ring.from_expr(z) for z in F]
one=ring.one
zero=ring.zero
marked=set(initial+[zero])
counts=dict(rem=0,spoly=0,monic=0)
o_rem, o_monic, o_spoly=PolyElement.rem,PolyElement.monic,GB.spoly
def ensure(p):
    assert p in marked,('unverified expression',len(p))
def mark(p):
    marked.add(p)
    return p
def checked_rem(p,ds):
    ensure(p)
    for d in ds:ensure(d)
    r=o_rem(p,ds)
    if not r: return zero # zero needs no ideal proof and cannot introduce a relation
    qs,r2=p.div(ds)
    assert r==r2 and p==r+sum((q*d for q,d in zip(qs,ds)),zero)
    counts['rem']+=1
    return mark(r)
def checked_monic(p):
    ensure(p)
    v=o_monic(p)
    assert v*p.LC==p
    counts['monic']+=1
    return mark(v)
def checked_spoly(p,q,R):
    ensure(p);ensure(q)
    d=R.monomial_lcm(p.LM,q.LM)
    a=R.monomial_div(d,p.LM)
    b=R.monomial_div(d,q.LM)
    v=o_spoly(p,q,R)
    assert v==p.mul_monom(a)-q.mul_monom(b)
    counts['spoly']+=1
    return mark(v)
PolyElement.rem=checked_rem
PolyElement.monic=checked_monic
GB.spoly=checked_spoly
try:
    basis=GB._buchberger(initial,ring)
finally:
    PolyElement.rem=o_rem
    PolyElement.monic=o_monic
    GB.spoly=o_spoly
for b in basis:ensure(b)

assert one in basis
print('a=0 q-pole minor ideal contains 1 via checked remainder/S-polynomial identities',counts,flush=True)
print('MF25_RUNIT_TIED_D11_FEEDBACK_WALL_ALL_POLES_EMPTY_667_OK',flush=True)
