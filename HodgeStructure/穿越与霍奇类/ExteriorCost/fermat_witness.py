"""Local witnesses in the ten remaining degrees. Pure integer arithmetic."""
from itertools import product
from math import gcd, factorial

def word(m,w,mark):
    def f(x): return int(min(x%m,-x%m) in mark)
    assert not f(0) and (m%2 or not f(m//2))
    for p in range(1,m+1):
        if m%p:continue
        for a in range(m):
            assert not (sum(f(a+i*(m//p)) for i in range(p))-f(p*a))%2,(m,p,a)
    assert all(x%m for x in w)
    for u in range(1,m):
        if gcd(m,u)==1:assert 2*sum((u*x)%m for x in w)==len(w)*m,(m,u)
    assert sum(map(f,w))%2,m
    print('checked',m)
for args in [
    (12,(1,4,9,10),{3}),
    (15,(1,6,10,13),{5}),
    (20,(1,4,17,18),{3,7}),
    (21,(1,4,18,19),{2,5}),
    (28,(1,9,21,25),{7}),
    (33,(19,7,13,10,28,22),{11}),
    (39,(1,16,22,7,34,37),{1,14}),
    (110,(1,31,81,91,71,55),{17,19,27,28,38,41}),
    (70,(2,6,10,56,66,43,45,52),{14,28}),
    (114,(39,57,63,80,103,1,25,43,57,102),{13,25,32,35,41,44}),
]:word(*args)

def roots(m,a,patterns,N):
    assert sum(a)%m==0
    d=sum(h for h,v in patterns)-2
    Ns=factorial(d)
    assert len(set(v for h,v in patterns))==len(patterns)
    assert any(h==1 for h,v in patterns)
    special=0
    for h,v in patterns:
        assert min(v)==0 and max(v)>0
        if sum(x*y for x,y in zip(a,v))%m:special+=h
        Ns//=factorial(h)
    assert all(sum(h*v[j] for h,v in patterns)==d for j in range(5))
    assert special==2 and Ns==N
    for c in product(*(range(h+1) for h,v in patterns)):
        if sum(c)<2:continue
        assert min(sum(t*v[j] for t,(h,v) in zip(c,patterns)) for j in range(5))<=sum(c)-2
    n=N; prime=[]
    for p in range(2,31):
        while n%p==0:
            n//=p
            if m%p:prime.append(p)
    assert n==1
    print('cover',m,d,N,'possible remaining primes',prime)
roots(70,(2,6,10,56,66),[
    (3,(2,0,0,0,1)),(1,(0,0,0,5,0)),(2,(0,3,0,1,1)),(1,(0,0,7,0,0)),
    (1,(0,0,0,0,1)),(1,(1,1,0,0,1))
],420)

roots(114,(39,57,63,80,103),[
    (1,(0,2,0,0,0)),(1,(1,0,1,3,0)),(1,(1,0,3,0,0)),(1,(2,0,0,1,4)),
    (2,(0,1,0,0,0))
],12)
roots(114,(1,25,43,57,102),[
    (1,(0,0,0,0,19)),(11,(0,0,0,2,0)),(2,(0,1,5,0,1)),(3,(1,5,0,0,1)),
    (7,(3,1,2,0,0)),(2,(0,0,0,1,0))
],128501493120)
