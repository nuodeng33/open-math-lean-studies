"""Finite checks for sextic labels and two genuine decompositions of one orbit.
Run with Python 3 only. The unrestricted group theorem is proved in Lean.
"""
from itertools import product, permutations
from collections import Counter
from fractions import Fraction

if not __debug__:
    raise SystemExit("Run without -O.")

def letters():
    words = [abc for abc in product(range(1, 6), repeat=3) if sum(abc) % 6 == 0]
    assert len(words) == 20
    basic = [x for x in words if min(x) > 1 and max(x) < 5]
    special = [x for x in words if min(x) == 1 or max(x) == 5]
    assert basic == [(2,2,2),(4,4,4)]
    assert len(special) == 18
    print("Fermat labels",len(words),"point or divisor reduction",len(special),"remaining",basic)

def paired():
    ys = sorted(permutations(range(3)))
    partitions = []
    for labels in product(range(3), repeat=3):
        cells = tuple(tuple(i for i,row in enumerate(ys) if row[t]==labels[t]) for t in range(3))
        if all(sum(i in c for c in cells) == 1 for i in range(6)):
            partitions.append((labels,cells))
    assert len(partitions)==3
    ref = tuple(tuple(i for i,row in enumerate(ys) if row[0]==v) for v in range(3))
    chosen = partitions[0][1]
    assert chosen[0]==ref[0]
    assert not set(chosen[1:]).intersection(ref[1:])
    assert {len(i) for i in chosen}=={2}
    for g in ys:
        inv = tuple(g.index(i) for i in range(3))
        for a in range(3):
            assert ((ys.index(inv) in chosen[a]) == (g[0] == a))
            assert ((ys.index(inv) in ref[a]) == (g[a] == 0))
    print("S3 rows",ys)
    print("same slot, three labels",ref)
    print("three slots, same label",chosen)
    print("all conjugates PASS")

def four():
    ys = tuple((i//2,i,(i+2)%4) for i in range(4))
    cells = tuple(tuple(i for i,y in enumerate(ys) if y[j]==a) for j,a in enumerate((0,2,1)))
    assert sorted(map(len,cells))==[1,1,2]
    assert sorted(i for c in cells for i in c)==list(range(4))
    print("four row example",cells)

def dimensions():
    # Hodge numbers of the fixed subspace of the fourfold source in degree four.
    ps=Counter()
    for w in product(range(1,6),repeat=3):
        if sum(w) not in (6,12): continue
        q=int(sum(w)==6)
        ans=Counter({q:1})
        for i in w:
            t=Counter()
            for j,c in ans.items():
                t[j+1]+=c*(i-1)
                t[j]+=c*(5-i)
            ans=t
        ps.update(ans)
    assert sum(ps.values())==20*4**3
    assert ps[0]==ps[4]==1 and ps[1]==ps[3]
    print("four H1 slots only",sorted(ps.items()),sum(ps.values()))
    triples=[(a,b,c) for a in range(2,26) for b in range(a,26) for c in range(b,26)
        if Fraction(1,a)+Fraction(1,b)+Fraction(1,c)==1]
    assert triples==[(2,3,6),(2,4,4),(3,3,3)]
    print("averaged triples up to 25",triples)
    # The first one is absent for exact three-coset partitions by Sextic.source.
    print("independent finite checks PASS")

letters()
paired()
four()
dimensions()
