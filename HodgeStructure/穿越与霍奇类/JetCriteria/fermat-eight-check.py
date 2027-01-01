"""Exhaust 8,192 normalized sign matrices for the 4,3,5,7 top component.
All integers. The centered signatures are packed by a linear functional of
base 4096. A vanishing vector necessarily has packed value zero. Coordinates
of the uncentered six-letter signature are <4096, so its extraction is exact.
"""
if not __debug__: raise RuntimeError('run without optimization')
from math import gcd
from itertools import product, combinations
m=420
units=[u for u in range(1,m//2) if gcd(u,m)==1]
ss=[sum((u*x%m)<<(12*i) for i,u in enumerate(units)) for x in range(m)]
base=sum(210<<(12*i) for i in range(len(units)))
atoms={f-base for f in ss[1:]}
pairs={f+g for f in atoms for g in atoms}
cores={}
mins=999
for A2,A3,B2 in product([-1,1],repeat=3):
    slots=[(i*a,j*b) for i,a in enumerate((1,A2,A3),1) for j,b in enumerate((1,B2),1)]
    choices=[[ (105*a+140*g+a*g*(60*u+84*v))%m for a,g in product([-1,1], repeat=2)] for u,v in slots]
    assert 389 in choices[0]
    choices[0]=[389]
    for core in product(*choices):
        bits=sum(ss[i] for i in core)
        z=bits-6*base
        assert all(gcd(x,m)==1 for x in core)
        v=max(abs(((bits>>(12*i))&4095)-3*m) for i in range(len(units)))
        mins=min(mins,v)
        assert z not in pairs,(core,z)
        cores[core]=z
print('minimum',mins,len(cores))
assert len(cores)==8192 and mins==336
from collections import defaultdict
for keep in (3,4):
    seen=0
    for ix in combinations(range(1,6),keep):
        bins=defaultdict(list)
        for c,z in cores.items():
            key=tuple(c[i] for i in ix)
            old=bins[key]
            for v in old:
                seen+=1
                assert v+z!=0
                if keep==4:
                    assert (v+z)%2 or (v+z)//2 not in atoms
            old.append(z)
    print('nontrivial comparisons sharing',keep+1,'slots with repeats',seen)
