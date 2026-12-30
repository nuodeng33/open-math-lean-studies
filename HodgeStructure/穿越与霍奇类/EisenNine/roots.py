"""The eight-dimensional Euclidean model, vectors multiplied by two."""
from itertools import combinations,product
def pair(i,j,s=-1):
    return tuple(2*int(k==i)+2*s*int(k==j) for k in range(1,9))

def roots():
    first=[pair(i,j,s) for i,j in combinations(range(1,9),2) for s in (1,-1)]
    return set(first+[tuple(-t for t in x) for x in first]+
        [x for x in product((-1,1),repeat=8) if x.count(-1)%2==0])

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def ref(x,y):
    q=dot(x,y)
    assert q%4==0
    return tuple(a-(q//4)*b for a,b in zip(x,y))

def a2pairs():
    ab=[(pair(1,2),pair(2,3)),(pair(4,5),pair(5,6)),
        (pair(7,8),(-1,-1,-1,1,1,1,-1,1)),
        (pair(7,8,1),(1,1,1,1,1,1,-1,-1))]
    r=roots()
    for j,(x,y) in enumerate(ab):
        assert x in r and y in r and dot(x,y)==-4
        for s,t in ab[:j]:
            assert all(dot(i,k)==0 for i in (x,y) for k in (s,t))
    return ab
