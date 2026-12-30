"""Integral Smith factors for two disjoint three-row alternating blocks."""
from collections import Counter
from itertools import combinations, permutations, product


def sign(w):
    return (-1)**sum(x>y for i,x in enumerate(w) for y in w[i+1:])


def splits(t,n):
    for a in combinations(t,n):
        yield a,tuple(x for x in t if x not in a)


def width(w):
    d=[]
    for i,y in enumerate(w):
        d.append(1+max((d[j] for j in range(i) if w[j]>=y),default=0))
    return max(d)


def words():
    for pos in permutations(range(6),4):
        w=[4]*6
        for i,j in enumerate(pos):
            w[j]=i
        yield tuple(w)


def matrix(idx):
    for r,s in splits(tuple(range(6)),3):
        for a,b in splits(tuple(range(4)),2):
            if 0 not in a:
                continue
            row=[0]*len(idx)
            for x,y in product(permutations(r),permutations(s)):
                w=[4]*6
                for i,j in list(zip(x,a))+list(zip(y,b)):
                    w[i]=j
                row[idx[tuple(w)]]+=sign(x)*sign(y)
            assert sum(map(abs,row))==36
            yield row


def smith(m):
    factor=1
    counts=Counter()
    while True:
        entries=((abs(x),i,j) for i,row in enumerate(m) for j,x in enumerate(row) if x)
        pivot=min(entries,default=None)
        if pivot is None:
            return counts
        v,i,j=pivot
        if v!=1:
            assert v==2 and factor==1
            assert all(x%2==0 for row in m for x in row)
            m=[[x//2 for x in row] for row in m]
            factor*=2

        lead=m.pop(i)
        assert abs(lead[j])==1
        counts[factor]+=1
        for r in range(len(m)):
            c=m[r][j]*lead[j]
            if c:
                m[r]=[u-c*v for u,v in zip(m[r],lead)]
            assert m[r][j]==0
            # Column j is now supported only on the pivot row. Removing
            # both is equivalent to first clearing the rest of that row.
            m[r].pop(j)


idx={w:i for i,w in enumerate(words())}
assert len(idx)==360 and sum(width(w)==2 for w in idx)==42
rows=list(matrix(idx))
assert len(rows)==60
factors=smith(rows)
assert factors=={1:38,2:4}
print("rank of full top numerator lattice",42)
print("nonzero Smith factors",dict(factors))
