"""No numerical optimization. Check all zero-sum triples and five-tuples at 114.
Exact unit type, parity detector and five obstructions.
"""
from math import gcd
from itertools import product
m=114
U=[i for i in range(1,m) if gcd(i,m)==1]
non=[i for i in range(1,m//2+1) if gcd(i,m)>1]
M={13,25,32,35,41,44}
def parity(i):return int(min(i%m,-i%m) in M)
assert not parity(0) and not parity(57)
for r in (2,3,19):
    for i in range(m):
        assert sum(parity(i+k*m//r) for k in range(r))%2==parity(r*i)
# If y annihilates the five coefficients a, wt dot y >= bound.
# Check all nonnegative vectors with weight strictly below bound.
weights={
 (1,21,31,76,99): (57,(3,6,17,19,12)),
 (1,25,43,57,102): (1368,(241,211,217,684,72)),
 (1,25,54,57,91): (114,(14,8,15,57,20)),
 (1,32,50,54,91): (570,(85,212,146,30,97)),
 (1,38,48,50,91): (342,(17,114,94,52,65)),
}
keyblock=(1,25,43,57,102)
def dot(a,v):return sum(x*y for x,y in zip(a,v))
def orbit(a):
    return min(tuple(sorted(t*x%m for x in a)) for t in U)
for a,(k,b) in weights.items():
    assert sum(b)*24==(25 if a==keyblock else 24)*k
    assert orbit(a)==a
    for v in product(*(range((k-1)//x+1) for x in b)):
        if 0<dot(b,v)<k:assert dot(a,v)%m

def words(r,total,low=1):
    if r==1:
        if low<=total<m:yield (total,)
        return
    for x in range(max(low,total-(r-1)*(m-1)),min(m,total//r+1)):
        for tail in words(r-1,total-x,x):
            yield (x,)+tail
def profile(a):
    b=len(a)//2
    result=0
    for t in U[:len(U)//2]:
        d=sum(x*t%m for x in a)//m-b
        if d not in (0,1):return None
        result=2*result+d
    return result
def ruled_out(a):
    for t in non:
        t1,t2,t3,t4,t5=(x*t%m for x in a)
        if t1*t2*t3*t4*t5 and t1+t2+t3+t4+t5 in (m,4*m):return True
    return False
seen={};candidates=set()
for n in [3,5]:
    cnt=[0,0,0,0]
    for a in words(n,m*(n//2)):
        cnt[0]+=1
        if n==5 and any((m-v) in a[i+1:] for i,v in enumerate(a)):continue
        cnt[1]+=1
        h=profile(a)
        if h==None:continue
        cnt[2]+=1
        if n==5 and ruled_out(a):continue
        cnt[3]+=1
        sign=sum(map(parity,a))%2
        canonical=orbit(a)
        killed=canonical in weights and canonical!=keyblock
        if killed:continue
        other=seen.get((h,1-sign),set())
        for b in other:
            assert keyblock in (b,canonical),(a,b)
            candidates.add(tuple(sorted((canonical,b))))
        seen.setdefault((h,sign),set()).add(canonical)
    print(n,cnt)
print(*sorted(candidates),sep='\n')

b=weights[keyblock][1]
tight=[z for z in product(*(range(1368//t+1) for t in b))
       if dot(z,b)==1368 and dot(z,keyblock)%114==0]
assert tight==[(0,0,0,0,19),(0,0,0,2,0),(0,1,5,0,1),(1,5,0,0,1),(3,1,2,0,0)]
assert all(dot(row,(1,12,2,3,7))==24 for row in zip(*tight))
print("equality rows",tight)
