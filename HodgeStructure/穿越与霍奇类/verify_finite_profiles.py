"""Independent small checks of the complete profile criterion (note 78).
For d=1 we search all permutations on six letters. We count cycles
including fixed points. No assumption on the cycle type outside the two
marked axes is used. All computations use Python integers.
"""
from itertools import permutations
from collections import defaultdict
from fractions import Fraction as F


def product(x,y):
    return tuple(x[a] for a in y)


def inverse(x):
    y=list(x)
    for i,j in enumerate(x):
        y[j]=i
    return tuple(y)


def cycles(p):
    result=[]
    available=set(range(len(p)))
    while available:
        j=min(available)
        points=[]
        while j in available:
            points.append(j)
            available.remove(j)
            j=p[j]
        result.append(tuple(points))
    return result


def typ(p):
    return tuple(sorted(map(len,cycles(p))))


def transitive(a,b):
    reach={0}
    while True:
        nxt=reach|{a[i] for i in reach}|{b[i] for i in reach}
        if nxt==reach:
            return len(reach)==len(a)
        reach=nxt


def partitions(n,start=1):
    if n==0:
        yield ()
    for i in range(start,min(5,n)+1):
        for tail in partitions(n-i,i):
            yield (i,)+tail


def main():
    all6=list(permutations(range(6)))
    T={x:typ(x) for x in all6}
    by_length=defaultdict(list)
    for x,t in T.items():
        by_length[6-len(t)].append(x)
    # All axis cycle types. Simultaneous conjugation fixes a representative
    # of the first type, so it suffices to vary all second permutations.
    first={T[x]:x for x in all6 if all(e%3==0 for e in T[x])}
    second=[x for x in all6 if all(e%2==0 for e in T[x])]
    axis={}
    for p,a in first.items():
        for b in second:
            if transitive(a,b):
                axis.setdefault((len(p),len(T[b])),{})[inverse(product(a,b))]=(a,b)
    assert len(axis)==6
    for (p,q),z in sorted(axis.items()):
        lengths=sorted({6-len(T[x]) for x in z})
        assert lengths==list(range(p+q-2,6,2))
        print("d=1 zero fibers",p,"pole fibers",q,"product lengths",lengths)
    # Dynamic programming, one transition for every attainable product.
    # A level stores explicit tuples of permutations with that product.
    table={():{tuple(range(6)):()}}
    def targets(shape):
        if shape not in table:
            out={}
            for x,v in targets(shape[:-1]).items():
                for p in by_length[shape[-1]]:
                    out.setdefault(product(x,p),v+(p,))
            table[shape]=out
        return table[shape]
    for g in range(4):
        count=0
        for (p,q),pairs in axis.items():
            for cuts in partitions(p+q+2*g-2):
                out=targets(cuts)
                z=next(z for z in pairs if z in out)
                a,b=pairs[z]
                assert transitive(a,b)
                acc=product(a,b)
                for r,l in zip(out[z],cuts,strict=True):
                    acc=product(acc,r)
                    assert 6-len(T[r])==l
                assert acc==tuple(range(6))
                assert 12-(12-p-q+sum(cuts))==2-2*g
                assert 2-p+3-q+sum(cuts)==5+2*g-2
                count+=1
        print("d=1 genus",g,"exhausted partitions of all saturated deficits",count)
    possible=[(i,j) for i in range(1,7) for j in range(1,7)
              if (6-i)+(6-j)<=3]
    assert min(i+j for i,j in possible)==9
    assert [p for p in possible if sum(p)==9]==[(3,6),(4,5),(5,4),(6,3)]
    print("Two prescribed ordinary shapes in the Hopf case:",len(possible),
          "feasible pairs with both counts at most 6")
    # Exact check of the local folding operation.
    pts=[(F(-1),F(-1)),(F(-1,3),F(0)),(F(0),F(-1,3)),(F(1),F(1))]
    roots=set()
    for (x,y),(u,v) in zip(pts,pts[1:]):
        assert x<u and y!=v
        if y*v<=0:
            roots.add(x-y*(u-x)/(v-y))
    assert roots=={F(-1,3),F(1,4)}
    print("Local fold:",sorted(roots),"PASS")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    main()
