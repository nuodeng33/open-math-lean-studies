"""Exact finite checks in notes 147-149. No geometry is decided by this code."""
from fractions import Fraction as F
from itertools import product, combinations
from collections import Counter
from math import comb, prod


def four_sets():
    # Tight intervals containing one specified slot and missing another.
    remaining = F(2, 5) * comb(21, 4)
    assert remaining == 2394
    cost = F(0)
    for r in range(1, 17):
        weight = 0 if r in (1, 16) else F(1, 2) if r in (2, 15) else 1
        cost += weight * 420 * F(5 * min(r, 17-r), r*(17-r))
    assert cost == F(1021690, 429)
    assert remaining - cost == F(5336, 429)
    print("Four-set estimate", remaining, cost, "net", remaining-cost)
    # A three-slot positive restriction fixes all triangle signs.
    edges = list(combinations(range(4), 2))
    keep = []
    for signs in product((-1, 1), repeat=6):
        if all(3 + sum(t*s[i]*s[j] for t,(i,j) in zip(signs,edges)) > 0
               for s in product((-1,0,1), repeat=4) if s.count(0)==1):
            f=[1]+list(signs[:3])
            assert all(t == f[i]*f[j] for t,(i,j) in zip(signs,edges))
            keep.append(signs)
    assert len(keep)==8
    # Orthogonal pairs give -1 < L < 3; L is odd.
    allowed = [x for x in range(-5,6,2) if 3-2+x>0 and 3-x>0]
    assert allowed==[1]
    assert all(3-sum(t)<=0 for t in product(allowed,repeat=3))
    print("Four-slot tests:",len(keep),"balanced choices, none meets all strict inequalities")


def by_profiles():
    # A profile is the four multiplicities AFTER including the last input.
    # The sixth copy is possible only from the linear term.
    c = Counter()
    l = Counter()
    for v in product(range(0,6,2),repeat=4):
        c[v] = prod(comb(5,t) for t in v)
    for j in range(4):
        for v in product(*(range(1,6,2) if i==j else range(0,6,2) for i in range(4))):
            u = tuple(t+(j==i) for i,t in enumerate(v))
            l[u] += prod(comb(5,t) for t in v)
    return c,l


def by_masks():
    counts = [k.bit_count() for k in range(32)]
    c,l = Counter(), Counter()
    for mask in range(1<<20):
        v = tuple(counts[(mask>>j)&31] for j in (0,5,10,15))
        odd = [i for i,t in enumerate(v) if t%2]
        if not odd: c[v]+=1
        if len(odd)==1:
            j = odd[0]
            u = tuple(t+(i==j) for i,t in enumerate(v))
            l[u]+=1
    return c,l


def odd():
    c,l = by_profiles()
    assert (c,l)==by_masks()
    assert sum(c.values()) == 16**4 and sum(l.values()) == 4*16**4
    w={k:l[k]-c[k] for k in set(c)|set(l)}
    assert w[0,0,0,0]==-1
    assert sorted(x for k,x in w.items() if sum(k)==2)==[-5]*4
    assert all(x>=0 for k,x in w.items() if sum(k)>=4)
    assert sum(x for x in w.values() if x>0)==196629
    assert sum(x for k,x in w.items() if 6 in k)==4*16**3
    assert 39*309**2 < 19*196629 <= 39*311**2
    print("Walsh counts", sum(c.values()),sum(l.values()),
          "sixfold",sum(x for k,x in w.items() if 6 in k))
    print("Coefficients -1, -20, positive weight 196629. D odd => 311, d >=",311*1024)


if __name__=="__main__":
    four_sets()
    odd()
