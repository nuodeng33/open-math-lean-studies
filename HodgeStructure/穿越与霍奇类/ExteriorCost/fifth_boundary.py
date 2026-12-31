"""Characters of SL_5 invariants in powers of the second exterior power.
The values use only permutation cycle sizes and an integer coefficient recurrence.
"""
from collections import Counter
from math import factorial,prod
from itertools import permutations,combinations
from functools import lru_cache

def partitions(n,lo=1):
    if not n:
        yield ()
    for i in range(lo,n+1):
        for p in partitions(n-i,i):
            yield (i,)+p

@lru_cache(maxsize=None)
def orbit(h):
    return [(a,(-1)**sum(a[i]>a[j] for i,j in combinations(range(h),2))) for a in permutations(range(h))]

@lru_cache(maxsize=100000)
def pair_coeff(parts,w):
    if not parts:return int(not any(w))
    if w[0]<0 or w[-1]>sum(parts):return 0
    step=parts[-1];total=0
    for i,j in combinations(range(len(w)),2):
        if w[i]<step:continue
        x=list(w);x[i]-=step;x[j]-=step
        total+=pair_coeff(parts[:-1],tuple(sorted(x)))
    return total

def determinantTrace(parts,h=5):
    assert sum(parts)%h==0
    d=2*sum(parts)//h
    return sum(s*pair_coeff(parts,tuple(sorted(d+u-i for i,u in enumerate(a)))) for a,s in orbit(h))

def forward(parts,h=5):
    d={(0,)*h:1}
    for size in parts:
        e=Counter()
        for w,n in d.items():
            for i,j in combinations(range(h),2):
                y=list(w);y[i]+=size;y[j]+=size
                e[tuple(sorted(y))]+=n
        d=e
    power=2*sum(parts)//h
    terms=Counter()
    for a,s in orbit(h):
        t=tuple(sorted(power+u-i for i,u in enumerate(a)))
        terms[t]+=s
    ans=0
    for t,s in terms.items():
        if not s: continue
        count=factorial(h)//prod(factorial(f) for f in Counter(t).values())
        ways,rem=divmod(d.get(t,0),count)
        assert rem==0
        ans+=s*ways
    return ans

def cycle_size(parts):
    return factorial(sum(parts))//prod(u**r*factorial(r) for u,r in Counter(parts).items())

def anti(n,h=5):
    d=0;ct=0
    for p in partitions(n):
        sign=(-1)**(n-len(p))
        x=determinantTrace(p,h)
        assert x==forward(p,h),(p,x)
        k=cycle_size(p)
        if n==5: print(p,k,x)
        d+=sign*k*x*x
        ct+=k
    assert ct==factorial(n) and d%ct==0
    return d//ct
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    for n,expect in [(5,1),(10,2),(15,63)]:
        x=anti(n)
        assert x==expect
        print(n,x,flush=True)
