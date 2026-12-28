"""Finite checks for Notes 106-108. No geometric claim is assumed to follow from them."""
from math import comb, factorial
from itertools import product
from fractions import Fraction

if not __debug__:
    raise RuntimeError("Run without -O")
def cycle(n):
    states={}
    for b in product((0,1),repeat=n):
        x=tuple(1+b[i]-b[(i+1)%n] for i in range(n))
        K=tuple(j for j,t in enumerate(x) if t!=1)
        assert len(K)%2==0
        states.setdefault(K,set()).add(x)
        # The rank of a proper nonempty subset counts the incident edges.
    assert sum(map(len,states.values()))==2**n-1
    for K,S in states.items():
        assert len(S)==(2 if K else 1)
        if K:
            u,v=sorted(S)
            assert all(u[i]+v[i]==2 for i in range(n))

for n in range(3,13):
    cycle(n)

def rank(i,t):
    return min(21,i+min(i,2)+2*t)
def packing(i,t):
    R=21-i-t
    if rank(i,t)==21:return 0
    w=[[0]*(16-t) for _ in range(7-i)]
    for a in range(7-i):
        for b in range(16-t):
            if not a+b or a+b==21:continue
            if rank(i+a,t+b)-rank(i,t)>a+b:continue
            for x in range(a,7-i):
                for y in range(b,16-t):
                    w[x][y]=max(w[x][y],1+w[x-a][y-b])
    return max(max(row) for row in w)
for i in range(7):
    for t in range(16):
        q=rank(i,t)-i-t
        assert q>=int(0<i+t<21)
        assert packing(i,t)<=2*q
        loss=0
        if i<6:loss+=(6-i)*(2-rank(i+1,t)+rank(i,t))
        if t<15:loss+=(15-t)*(2-rank(i,t+1)+rank(i,t))
        assert loss<=2*q
assert rank(3,0)==5
print("Cycles n=3..12 and all 112 projection types of the rank counterexample PASS")

n=21
L=[1]+[2*comb(n,2*k) for k in range(1,11)]
assert sum(L)==2097151
D=sum(Fraction(2**11,2**k)*z for k,z in enumerate(L))
assert D==154453812
print("Rows by difference size",L,"total",sum(L))
print("Degree divided by 21!",D,"degree",D*factorial(n))

pg=sum((n-j)*comb(19,j-1) for j in range(1,n))
tr=sum((n-j)*comb(n,j) for j in range(1,n))
assert pg==21*2**18==5505024
assert tr==21*(2**20-1)==22020075
print("Equality case: h^(2,0) and b2-rho floors",pg,tr)
print("PASS")
