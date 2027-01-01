from math import gcd
from itertools import combinations_with_replacement
U=[i for i in range(1,70) if gcd(140,i)==1]
def X(a):
    if a%7==0 or a%5==0:return (0,0)
    v=(a*2)%5
    def A(k):
        return ((1,0),(0,1),(0,-1),(-1,0))[k%5-1]
    if a%4==0:return tuple(2*i for i in A(v))
    if a%2==0:return tuple(2*(x-y) for x,y in zip(A(2*v),A(v)))
    return tuple(x-y for x,y in zip(A(4*v),A(2*v)))
T={};cnt=0
for a,b in combinations_with_replacement(range(1,140),2):
    c=140-a-b
    if c<b:continue
    w=(a,b,c)
    cnt+=1
    p=tuple(sum(i*t%140 for i in w) for t in U)
    h=tuple(sum(row)%12 for row in zip(*(X(i) for i in w)))
    assert T.setdefault(p,h)==h,(w,p,T[p],h)
print(cnt,len(T))
