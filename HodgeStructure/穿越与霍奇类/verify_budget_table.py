"""Checks for finite triangular tables, the interpolation nodes and winding examples.
This checks arithmetic only. The planar constructions are mathematical proofs in 117--122.
"""
from fractions import Fraction as F
from math import gcd, lcm, prod
from itertools import product

def ensure(x):
    if not x:
        raise ArithmeticError("check failed")

def grids(n,hi):
    keys=[(a,b) for b in range(n) for a in range(b+1)]
    t={}
    def gen(k):
        if k==len(keys):
            yield t.copy()
            return
        i,j=keys[k]
        mx=min(t.get((i-1,j),hi),t.get((i,j-1),hi))
        for r in range(1,mx+1):
            t[i,j]=r
            yield from gen(k+1)
        del t[i,j]
    yield from gen(0)

def le(p,q):
    return p[0]<=q[0] and p[1]<=q[1]
def corners(t):
    return {p:r for p,r in t.items() if r>1 and all(t[q]<r for q in t if q!=p and le(p,q))}
def read(terms,x):
    return max([1]+[v for q,v in terms.items() if le(x,q)])
for n,h in [(3,8),(4,5),(5,4),(6,3)]:
    count=proper=nonproper=neither=0
    for t in grids(n,h):
        count+=1
        core=corners(t)
        for p in t:
            ensure(t[p]==read(core,p))
        for p in core:
            alt=core.copy()
            del alt[p]
            ensure(t[p]>read(alt,p))
        u=[t[i,n-1] for i in range(n)]
        pro=all(a%b==0 for a,b in zip(u,u[1:]))
        non=(u[-1]==1)
        proper+=pro
        nonproper+=non
        neither+=not(pro or non)
        m=2*lcm(*t.values())
        k=lcm(*t.values())
        k2=(1+(k%2==0))*k
        for r in set(t.values()):
            ensure(k%r==0 and k2//gcd(k2,2*k//r)==r)
        if pro:
            shifts=[m//u[0]]+[m//b-m//a for a,b in zip(u,u[1:])]
            for i,r in enumerate(u):
                ensure(r==m//gcd(m,sum(shifts[:i+1]),*shifts[i+1:]))
        if non:
            for i,r in enumerate(u):
                ensure(r==max([1]+[m//gcd(m,m//z) for z in u[i:-1]]))
    print("grid size, height, all, proper, nonproper, neither", n,h,count,proper,nonproper,neither)
# Lagrange factors in 118. The small term not involving the angular factor
# vanishes to second order at all selected circles.
for ell in range(1,9):
    tau=[(2*4**i)**2 for i in range(ell)]
    for j in range(1,ell+1):
        t0=16**j
        for i,t in enumerate(tau):
            a=F(t,t0)**(2*ell)*prod(F(t-u,t0-u)**2 for u in tau[:j])
            b=prod(F(t-u,t0-u)**2 for u in tau[j:])
            ensure((a==0 and b>0) if i<j else (a>0 and b==0))
            ensure(t*4<=t0 if i<j else t>=4*t0)
        for t in [t0-1,F(t0,3),t0+1,2*t0,10*t0,100*t0]:
            a=F(t,t0)**(2*ell)*prod(F(t-u,t0-u)**2 for u in tau[:j])
            b=prod(F(t-u,t0-u)**2 for u in tau[j:])
            ensure((t*a*a<t0*b*b)==(t<t0))
    for i,v in enumerate(tau):
        lp=sum((F(1,v-u) for u in tau if u!=v),F(0))
        for qp in [F(3,11),F(-2),F(0)]:
            lam=-lp-qp/2
            ensure(qp+2*lp+2*lam==0)
for i in range(301):
    v=F(i,20)
    ensure(v*(3-v)**2/4==1+(v-1)**2*(v-4)/4)
    ensure(v*(3-v)**2/4<=(1+v*(v-1)**2/8)**2)
print("118: exact node identities and dominance samples PASS")
# Every probe sees the order of one residue. Reading two probes by lcm
# always suffices. Picking one can take many more.
for m,r in [(2,1),(6,2),(105,3)]:
    probes=[(0,1)]+[(1,j) for j in range(r)]
    n=0
    for a,b in product(range(m),repeat=2):
        if gcd(a,b,m)!=1:
            continue
        n+=1
        vals=[m//gcd(m,a*x+b*y) for x,y in probes]
        ensure(max(vals)==m and lcm(*vals[:2])==m)
    print("122: modulus, number of probes, primitive pairs",m,len(probes),n)
print("PASS")
