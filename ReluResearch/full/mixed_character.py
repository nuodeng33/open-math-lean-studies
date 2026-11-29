"""Test all 64 signed-simplex mixed-volume functionals in dimension six mod 3.

Rows are exact mixed-volume values on polytopes already realizable at
multiplier two. Rank 64 excludes the entire candidate dual space. No
floating geometry or numerical tolerance is used.
"""
from itertools import combinations, product
from math import comb


def minus(a, b):
    return tuple(x-y for x,y in zip(a,b))


def cross(a,b):
    return tuple(a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3] for i in range(3))


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def vol3(points):
    """Normalized volume of conv(0,points), via nonzero-height triangular facets."""
    vol=0
    for a,b,c in combinations(points,3):
        normal=cross(minus(b,a),minus(c,a))
        height=dot(normal,a)
        if not height:
            continue
        sign=1 if height>0 else -1
        offsets=[sign*(dot(normal,p)-height) for p in points]
        if max(offsets)>0:
            continue
        if offsets.count(0)!=3:
            raise ValueError("A nonzero-height supporting facet is not a triangle")
        vol += abs(height)
    return vol


SIGNS=list(product((0,1),repeat=6))


def signed_face(k, different):
    """Mixed V_k(P[3], Q[k-3]) for an axis simplex with 'different' sign flips."""
    return sum(comb(different,p)
               for p in range(max(0,3-(k-different)),min(different,3)+1))


def row_reduce(row, pivots):
    v=[x%3 for x in row]
    for i in range(len(v)):
        p=v[i]
        if not p:
            continue
        if i not in pivots:
            pivots[i]=[(p*x)%3 for x in v]
            return
        v=[(x-p*y)%3 for x,y in zip(v,pivots[i])]


def main():
    pivots={}
    # Iterate through every translate under coordinate sign changes of each
    # signed, lower-dimensional coordinate-simplex probe.
    for k in (3,4,5):
        for face in combinations(range(6),k):
            for signs in product((0,1),repeat=k):
                row=[signed_face(k,sum(int(c!=e[i]) for c,i in zip(signs,face))) for e in SIGNS]
                row_reduce(row,pivots)
    assert len(pivots)==63, len(pivots)
    print("axis simplex tests: rank",len(pivots),"over F3; parity character survives")
    cols=[(1,0,0),(0,1,0),(0,0,1),(1,2,3),(0,-3,3),(2,-1,-1)]
    row=[vol3([tuple(((-1)**s)*z for z in p) for s,p in zip(e,cols)]) for e in SIGNS]
    parity=sum((-1)**sum(e)*c for e,c in zip(SIGNS,row))
    assert parity==2,parity
    row_reduce(row,pivots)
    assert len(pivots)==64
    print("skew tetrahedron:",parity,"on remaining character; total rank",len(pivots))


if __name__=="__main__":
    main()
