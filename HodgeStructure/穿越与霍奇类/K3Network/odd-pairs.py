"""Independent check of all two-support overlaps for p=11 and p=13.

Both support labels are specified by a type and a distinguished nonzero
element. Scale the first distinguished value to 1. For each label separately,
enumerate partial bijections of its occurrences. Distinguish a marked slot
by its coefficient 2. Equal slots with equal coefficients are exchangeable.
No inequalities from the intersection proofs are used to prune possibilities.
"""
from collections import Counter
from itertools import product, permutations, combinations
from functools import lru_cache
import sys

if not __debug__:
    raise RuntimeError("assertions required")

def validate(p):
    D = tuple(range(1, p))
    # A base greater than twice the maximum possible coefficient proves that
    # the single integer records every signed label multiplicity exactly.
    weight = [0] + [(1 if a*2 < p else -1) * (8*p)**min(a,p-a) for a in D]

    def coefficients(typ, a, v):
        if typ == 'C':
            return (1,1) if v==a else (1,)
        if typ == 'N':
            return (2,) if v==a else (1,)
        return () if v==a else ((1,2) if v==2*a%p else (1,))

    @lru_cache(None)
    def possibilities(x, y, v):
        opts = set()
        for k in range(min(len(x),len(y))+1):
            for i in combinations(range(len(x)), k):
                for j in permutations(range(len(y)), k):
                    opts.add(tuple(sorted((v,x[a],y[b]) for a,b in zip(i,j))) +
                             tuple((v,x[a],0) for a in range(len(x)) if a not in i) +
                             tuple((v,0,y[b]) for b in range(len(y)) if b not in j))
        return tuple(opts)

    @lru_cache(8192)
    def private(vals):
        costs = [0]*p
        allowed = set(range(p))
        for v,d in vals:
            allowed.discard(v if d==1 else (v*((p+1)//2))%p)
        for t in allowed:
            costs[t]=sum(weight[(v-d*t)%p] for v,d in vals)
        return tuple((t,costs[t]) for t in sorted(allowed))

    def valid(cells, shared):
        target = sum(weight[v] for v,i,j in cells)
        U=private(tuple((v,i) for v,i,j in cells if j==0))
        V=private(tuple((v,j) for v,i,j in cells if i==0))
        for t,x in U:
            for s,y in V:
                if t==s==0:
                    continue
                current=x+y
                for v,i,j in shared:
                    a = (v-i*t-j*s)%p
                    if not a:
                        break
                    current+=weight[a]
                else:
                    if current!=target:
                        return False
        return True

    def table(x,y,b,I):
        k=len(I)
        if y!='C':
            return False
        if x!='C':
            return k==1 and (I[0]==b or (x=='F' and I[0]==2 and b==1))
        if k==1:
            return I[0] in (1,b)
        if k==2:
            return I==(1,b) or (b==1 and I==(1,(p+1)//2))
        return I==D and b==p-1

    done=Counter()
    accepted=Counter()
    for x,y in (('N','N'),('N','F'),('F','F'),('N','C'),('F','C'),('C','C')):
        for b in D:
            choices=[possibilities(coefficients(x,1,v),coefficients(y,b,v),v) for v in D]
            for parts in product(*choices):
                cells=tuple(c for row in parts for c in row)
                shared=tuple(c for c in cells if c[1]*c[2])
                if not shared or all(i==j for _,i,j in cells):
                    continue
                I=tuple(v for v,_,_ in shared)
                observed=valid(cells,shared)
                expected=table(x,y,b,I)
                assert observed==expected,(p,x,y,b,shared,observed,expected)
                done[x+y]+=1
                if observed:
                    accepted[(x+y,len(I))]+=1
    print(p, 'checked', sum(done.values()), sorted(done.items()), 'valid', sum(accepted.values()), sorted(accepted.items()), flush=True)
if __name__=='__main__':
    for p in (map(int,sys.argv[1:]) if sys.argv[1:] else (11,13)):
        assert p in (11,13,17)
        validate(p)
