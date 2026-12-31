"""Independent finite check of the graph assignment step, including parallel edges."""
from collections import Counter
if not __debug__:
    raise RuntimeError("Assertions must be enabled.")
from itertools import product, combinations

def prufer(n,code):
    if n<2:
        return []
    d=[1]*n
    e=[]
    for x in code:
        d[x]+=1
    for x in code:
        y=d.index(1)
        e.append((y,x))
        d[y]=0
        d[x]-=1
    e.append(tuple(i for i,v in enumerate(d) if v))
    return e

def assignments(edges,banned):
    counts={0:1}
    for x,y in edges:
        new={}
        for m,c in counts.items():
            for z in (x,y):
                b=1<<z
                if (m|banned)&b==0:
                    new[m|b]=new.get(m|b,0)+c
        counts=new
    return counts

counts=Counter()
for n in range(1,7):
    allbits=(1<<n)-1
    for code in product(range(n),repeat=max(0,n-2)):
        edges=prufer(n,code)
        free=assignments(edges,0)
        assert free=={allbits^(1<<i):1 for i in range(n)}
        counts['free tree']+=1
        for m in range(1,1<<n):
            leftover=[(x,y) for x,y in edges if not ((m>>x)&(m>>y)&1)]
            connected=(len(leftover)+m.bit_count()==n)
            h=assignments(leftover,m)
            if connected:
                assert h=={allbits^m:1}
                counts['connected deletion']+=1
            else:
                assert not h
                counts['disconnected deletion']+=1
        for q in combinations(range(n),2):
            h=assignments(edges+[q],0)
            assert h=={allbits:2}
            counts['unicyclic presentations']+=1
            if q in edges or q[::-1] in edges:
                counts['double-edge presentations']+=1
print(dict(counts))
