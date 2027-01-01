"""Small exact witnesses for non-standard classes, all checks in integers.

The tables use rStation Hodge 117, tables 1--3, 184, Theorem A
(level 114 incidence rows reconstructed), and a separate level 35
triangular search for the character of 117 section 6.
Run with Python 3.10+, without -O.
"""
from math import gcd
from itertools import permutations

SURFACE = {
    12: (1,4,9,10),
    15: (1,6,10,13),
    20: (1,4,17,18),
    21: (1,4,18,19),
    28: (1,9,21,25),
    66: (1,25,44,62),
    78: (14,32,37,73),
}
TRIPLES = {
    35: ((33,1,1),(31,1,3),(8,28,34),(34,10,26)),
    44: ((1,2,41),(1,6,37),(13,33,42),(17,28,43)),
    51: ((1,1,49),(10,13,28),(18,34,50),(22,37,43)),
    52: ((1,5,46),(6,13,33),(17,41,46),(29,36,39)),
    114: ((5,1,108),(25,57,32),(39,109,80),(43,82,103)),
}
# The first coordinate is the number of distinct special points in the row.
# The following four slots are signed root/pole multiplicities, or J for
# a simple preimage of 1.
J=100
ROWS = {
 35: (
    (7, 0, 0, 0, J),
    (2,-1, 0, 0, 1),
    (5,-1, 0,-1, 0),
    (1, 2, 1, 1, 0),
    (5, 0, J, 0, 1),
    (7, J, 0, 1,-1),
    (2, 0, 2, 1, 0),
    (5, 1,-1,-1, 0),
    (10,0, 0, J, 0),
 ),
 44: (
    (11,0, 0, 0, J),
    (12,0, 0, J, 0),
    (2, 0, 1, 0,-1),
    (9, 1, 0, 0,-1),
    (3, 1, 0, 2, 1),
    (12,J, 0,-1, 0),
    (4,-1, 0, 1, 2),
    (2,-2, J, 0, 0),
    (2,-2,-1, 1, 0),
 ),
 51: (
    (17,0, 0, 1, 0),
    (24,0, 0, J, 0),
    (1, 0,-3, 1, 0),
    (12,1, 0,-1, 0),
    (12,J, 0,-1, 0),
    (3,-1, 1, 0,-1),
    (3,-1, J, 1, 1),
    (3,-2, 0, 1, J),
 ),
 52: (
    (24,0, 0, 0, J),
    (9, 0, 1, 1, 1),
    (9, 0, 1,-1, 0),
    (24,0, J, 0,-1),
    (9, 1,-1, J, 1),
    (4, J, 0, 0, 0),
    (5, J,-3, 0, 0),
    (3,-1, 0, 0, 2),
    (6,-1, 1, 0, 0),
 ),
 114: (
    (21,0, 0, J, 1),
    (20,0, 1,-2, 1),
    (24,0, 3, 1, 0),
    (92,0, J, 0, 0),
    (57,0,-1, 0, J),
    (16,0,-1, 1, 1),
    (19,1, 0, J, 0),
    (19,J,-1, 0,-3),
    (19,-1,0, 0, 0),
 ),
}
# A list of signed slots on which counting mod 2 detects the class.
DETECT = {
    12: (3,), 15: (5,), 20: (3,7), 21: (2,5), 28: (7,), 35: (1,6),
    44: (11,), 51: (17,), 52: (11,15), 66: (22,),
    110: (17,19,27,28,38,41),
    78: (5,10,16,23,29,31), 114: (13,25,32,35,41,44),
}
def letters(m,w):
    return tuple(w.count(i)-w.count(m-i) for i in range(1,(m+1)//2))

def index_two(m):
    """One full nonzero signature minor and a distribution minor of size 2."""
    n=(m-1)//2
    us=[u for u in range(1,n+1) if gcd(u,m)==1]
    rows=[]
    for p in range(2,m+1):
        if m%p!=0 or any(p%a==0 for a in range(2,p)):continue
        for j in range(1,m//p):
            w=tuple(j+k*(m//p) for k in range(p))+(m-p*j,)
            if p==2:w+=(m//2,)
            assert all(2*sum(x*u%m for x in w)==len(w)*m for u in us)
            rows.append(letters(m,w))
    rank=n-len(us)
    cols=set()
    for d in [1]*(rank-1)+[2]:
        a,b=next((i,j) for i,r in enumerate(rows)
                 for j,x in enumerate(r) if abs(x)==d)
        assert b not in cols
        cols.add(b)
        if d==2:break
        w=rows.pop(a)
        rows=[tuple(x-r[b]*w[b]*y for x,y in zip(r,w)) for r in rows]
    rows=[[2*(u*(i+1)%m)-m for i in range(n) if i not in cols] for u in us]
    for j in range(len(us)):
        row=rows.pop(next(i for i,v in enumerate(rows) if v[j]%1009))
        y=pow(row[j],-1,1009)
        rows=[[(x-v[j]*y*t)%1009 for x,t in zip(v,row)] for v in rows]
    print('lattice dimension, standard rank, index',n,rank,2)

def check_coin(m,w):
    index_two(m)
    assert not len(w)%2 and all(0<i<m for i in w)
    assert all(2*sum(i*u%m for i in w)==m*len(w)
               for u in range(1,m) if gcd(m,u)==1)
    support=DETECT[m]
    assert all(1<=i and 2*i<m for i in support)
    f=lambda i: int(min(i%m,(-i)%m) in support)
    for r in range(1,m+1):
        if m%r:continue
        for i in range(m):
            assert not (sum(f(i+j*(m//r)) for j in range(r))-f(r*i))%2
    assert sum(f(x) for x in w)%2==1
    print('balanced, all distributions killed, detected mod 2 at',m)

def lift(m,old,i,j):
    def s(a):return (a,a+m//2,m-2*a,m//2)
    assert letters(m,tuple(2*x for x in old))==letters(m,SURFACE[m]+s(i)+s(j))

def curves(m):
    ts=TRIPLES[m]
    assert len(ts)==4
    for a,b,c in ts:
        assert (a+b+c)%m==0 and gcd(a,b,m)==1
    check_coin(m,sum(ts,()))
    ds=[[0,0,0] for _ in range(4)]
    weights=[]; deps=[]
    for n,*row in ROWS[m]:
        assert n>=1 and len(row)==4 and any(row)
        assert row.count(J)<=1
        if J in row:
            deps.extend((row.index(J),j) for j,val in enumerate(row)
                        if val not in (0,J))
        W=0
        for j,u in enumerate(row):
            i=1 if u==J else 2 if u<0 else 0
            k=1 if u==J else abs(u)
            ds[j][i]+=n*k; W+=ts[j][i]*k
        weights.append((n,W))
    build=next(order for order in permutations(range(4))
               if all(order.index(i)<order.index(j) for i,j in deps))
    assert all(a==b==c>0 for a,b,c in ds)
    assert gcd(m,*(W for n,W in weights))==1
    D=sum(a for a,b,c in ds)
    G=sum(n*gcd(m,W) for n,W in weights)
    assert G>m*D
    print('order',''.join(str(i+1) for i in build),'degrees',
          tuple(a for a,b,c in ds),'weights',weights,'bound',m*D,G,m*D-G)
if __name__=='__main__':
    if not __debug__: raise RuntimeError('Use Python without -O')
    for m,w in SURFACE.items():check_coin(m,w)
    lift(66,(1,4,16,22,25,31),8,32)
    lift(78,(1,7,16,22,34,37),2,5)
    for m in TRIPLES:curves(m)
    # Arithmetic only. Geometry for this row uses a separate permutation argument.
    check_coin(110,(1,31,81,91,71,55))
