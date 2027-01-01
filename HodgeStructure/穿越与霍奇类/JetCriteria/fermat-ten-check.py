"""Integer separation tests above level 420 and exact sums at 660."""
if not __debug__: raise RuntimeError('run without optimization')
from math import gcd
from itertools import product
m=420
units=[u for u in range(1,m//2) if gcd(u,m)==1]
V=[[0 for _ in units]]+[[u*x%m-210 for u in units] for x in range(1,m)]
gram=[[sum(a*b for a,b in zip(v,w)) for w in V] for v in V]
loops=[0]*100
for A2,A3,B2 in product([-1,1],repeat=3):
    slots=[(i*a,j*b) for i,a in enumerate((1,A2,A3),1) for j,b in enumerate((1,B2),1)]
    choices=[[ (105*a+140*g+a*g*(60*u+84*v))%m for a,g in product([-1,1], repeat=2)] for u,v in slots]
    assert 389 in choices[0]
    choices[0]=[389]
    for core in product(*choices):
        s=[sum(row[x] for x in core) for row in gram]
        z=s
        for i in range(100):
            j=max(range(m),key=z.__getitem__)
            if sum(z[x] for x in core)>4*z[j]:
                loops[i]+=1
                break
            z=[x+y-4*t for x,y,t in zip(z,s,gram[j])]
        else:raise AssertionError(core)
print(sum(loops),'certificates',loops[:max(i for i,r in enumerate(loops) if r)+1])
assert sum(loops)==8192

def check660():
    m=660
    units=[u for u in range(1,m//2) if gcd(u,m)==1]
    V=[sum((u*x%m)<<13*j for j,u in enumerate(units)) for x in range(m)]
    target=sum((5*m)<<13*j for j,_ in enumerate(units))
    tries=0; survivors=[]
    for signs in product([-1,1],repeat=5):
        slots=[(i*a,j*b) for i,a in enumerate((1,*signs[:4]),1) for j,b in enumerate((1,signs[4]),1)]
        choices=[[ (165*a+220*g+a*g*(60*u+132*v))%m for a,g in product([-1,1], repeat=2)] for u,v in slots]
        assert 577 in choices[0]
        choices[0]=[577]
        left={sum(V[k] for k in sample):sample for sample in product(*choices[:5])}
        for sample in product(*choices[5:]):
            tries+=1
            key=target-sum(V[k] for k in sample)
            if key in left:survivors.append(left[key]+sample)
    print('660',tries,len(survivors),survivors[:20])
    assert not survivors
check660()
