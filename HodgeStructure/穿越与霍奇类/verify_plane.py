"""Integer and order checks in notes 110--116. No geometry is inferred by sampling."""
from fractions import Fraction as F
from itertools import product, combinations_with_replacement
from math import gcd, lcm, prod

def require(cond, detail=None):
    if not cond:
        raise ValueError(detail)

def orbit(k, shifts):
    seen = {0}
    queue = [0]
    while queue:
        a = queue.pop()
        for t in shifts:
            j = (a+t) % k
            if j not in seen:
                queue.append(j)
                seen.add(j)
    return len(seen)

def count(k, d):
    n = k//gcd(k,*d)
    require(n == orbit(k,d), (k,d))
    return n

# Computation in Q(sqrt(7)), represented by pairs.
def mul(a,b):
    x,y = a
    t,u = b
    return x*t+7*y*u, x*u+t*y
def add(a,b):
    return a[0]+b[0], a[1]+b[1]
for e in [-1,1]:
    x = (F(4,3),F(e,3))
    f = mul(mul(x,add(x,(-1,0))),add(x,(-3,0)))
    require(f==(F(-20,27),F(-14*e,27)))
    require(add(mul(x,add(mul((3,0),x),(-8,0))),(3,0))==(0,0))
require([count(12,d) for d in [[2,2,8],[4,8],[12]]] == [6,3,1])
print("110: two critical values in Q(sqrt(7)), orbit counts 6,3,1")

checks=0
for L in range(1,49):
    k=2*L
    for c in combinations_with_replacement([a for a in range(1,L+1) if L%a==0],5):
        m=c[::-1]
        if any(x%y for x,y in zip(m,m[1:])):
            continue
        b=[0]+[k//i for i in m]
        d=[y-x for x,y in zip(b,b[1:])]
        require(all(t%2==0 and 0<=t<=k for t in d))
        for i,a in enumerate(m):
            require(count(k,[sum(d[:i+1])]+d[i+1:])==a)
            checks+=1
print("111: merged-orbit checks for divisibility chains",checks)

checks=0
for H in range(1,9):
    m=2*lcm(*range(1,H+1))
    for c in combinations_with_replacement(range(1,H+1),5):
        r=c[::-1]
        d=[0]+[m//a if a>1 else 0 for a in r]
        e=[y-x for x,y in zip(d,d[1:])]
        require(all(s%2==0 and -m<=s<=m for s in e))
        group=[count(m,[sum(e[:i+1])]) for i in range(len(r))]
        require([max(group[i:]) for i in range(len(r))]==list(r))
        checks+=1
print("112: all five-entry nonincreasing lists for each H=1..8",checks)
require([count(60,d) for d in [[4],[6],[10],[4,6],[6-4]]] == [15,10,6,30,30])
print("114: simple loops 15,10,6. Two operations or their difference 30")

# Discrete model of the propagation proof. For an old sector, a nonempty
# collection of indices must be invariant under translation by d. Along a
# vertical segment whenever b < local radius, the occupied set is unchanged.
checks=0
for k in range(1,13):
    for d in range(k):
        chosen=(1<<k)-1
        def cycle(s):
            return ((s<<d)|(s>>(k-d))) & chosen
        need=min(s.bit_count() for s in range(1,chosen+1) if cycle(s)==s)
        require(need==count(k,[d]))
        checks+=1
print("115: all nonempty invariant subsets inspected for",checks,"cyclic actions")

v=2**23
def Q(r):
    return r**2*(r-1)**2*(r-5)**2*(r*r-1)**2*(r*r-25)**2
def der(r):
    return 2/r+2/(r-1)+2/(r-5)+4*r/(r*r-1)+4*r/(r*r-25)
require(32*F(22,7)**2 < 320 < 433 < Q(F(1,4)))
require(der(F(1,4))>0)
require(2/F(2)+4*F(2)/3-2/F(3)-8/F(21)>0)
require(Q(2)==142884)
require(1*4*36*625==90000<v)
require(25*16*144**2==8294400<v)
require(Q(-4)==590490000>70*v)
require(69*139**256>10**512)
for n in range(2,65):
    for label, local in [('A',[2,-2,0]),('B',[0,2,-2])]:
        ds=[sum(local[:i]) for i in [1,2,3]]
        require([count(2*n,[s]) for s in ds]==([n,1,1] if label=='A' else [1,n,1]))
print("116: exact inequalities, cyclic orbit counts n=2..64. PASS")
