"""Exhaust all monomial antichains for the small profile examples."""
from itertools import product

def divides(a,b):
    return all(x<=y for x,y in zip(a,b))

def chains(r,q):
    words = [v for v in product(range(q+1),repeat=r) if 1<=sum(v)<=q]
    def extend(terms,pool):
        yield tuple(sum(sum(v)<=j for v in terms) for j in range(1,q+1))
        for i,a in enumerate(pool):
            new = [b for b in pool[i+1:] if not divides(a,b) and not divides(b,a)]
            yield from extend(terms+[a],new)
    return set(extend([],words))

def sides(r,q):
    one = chains(r,q)
    first = lambda p: next((j for j,x in enumerate(p,1) if x>0),q+1)
    prof = {tuple(x+y for x,y in zip(I,K)) for I in one for K in one if first(I)+first(K)>q}
    for name,seqs in (("one side",one),("pair",prof)):
        for p in seqs:
            for j in range(q):
                if p[j]>(p[j-1] if j else 0):
                    t = list(p)
                    t[j]-=1
                    assert tuple(t) in seqs,(r,q,name,p,j)
    from math import comb
    peak = tuple(max(p[j] for p in prof) for j in range(q))
    assert peak==tuple(comb(n+r-1,n)*(1 if 2*n<=q else 2) for n in range(1,q+1))
    maximal = sorted(p for p in prof if all(p==u or not divides(p,u) for u in prof))
    if (r,q)==(3,2):
        assert maximal==[(0,12),(1,10),(3,9)]
    print((r,q),"one",len(one),"both",len(prof),"Pareto",maximal)

if __name__=="__main__":
    for r,q in ((1,7),(2,5),(3,2),(3,3),(4,2)):
        sides(r,q)

    from itertools import combinations_with_replacement
    for r in (3,4,19):
        coords = range(r)
        degree2 = set(combinations_with_replacement(coords,2))
        c = len(degree2)
        counts = []
        for j in range(r+1):
            remaining = {x for x in degree2 if min(x)>=j}
            g = c+j+len(remaining)
            assert 2*(2*c-g)-(r-1)*j==j*(r-j)
            counts.append((j,g))
        maximal = [p for p in counts if all(p==u or not divides(p,u) for u in counts)]
        assert len(maximal)==r
        print("two orders",r,"extreme",maximal[0],maximal[-1],"hidden",len(maximal)-2)
