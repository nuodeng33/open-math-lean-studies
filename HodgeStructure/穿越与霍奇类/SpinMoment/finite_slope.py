"""Exact finite-angle stability on the four-slot graph."""
from functools import lru_cache
from math import isqrt
from fractions import Fraction as F
from itertools import product, combinations

if not __debug__:
    raise RuntimeError("Run without -O.")


@lru_cache(maxsize=None)
def det(a):
    if len(a)==1:
        return a[0][0]
    return sum((-1)**j*x*det(tuple(r[:j]+r[j+1:] for r in a[1:]))
               for j,x in enumerate(a[0]) if x)


def L(v):
    a,b,c,d=v
    return -a+b,a+b,-c+d,c+d


def pair(s):
    return [(1,-s),(1,0) if s==1 else (0,1)]


def degree(signs,c,d):
    s,t,u,v=signs
    rows= [a+(0,0) for a in pair(s)]+[(0,0)+a for a in pair(u)]
    rows+= [tuple(z*q for z in (c,d) for q in a) for a in pair(t)]
    rows+= [tuple(z*q for z in (-d,c) for q in a) for a in pair(v)]
    rank=total=0
    for indices in combinations(range(8),4):
        A=tuple(rows[i] for i in indices)
        z=det(A)
        if not z:
            continue
        coeff=2**4*4**sum(i%2 for i in indices)
        rank+=coeff*z**4
        total+=4*coeff*z**3*sum(det(A[:i]+(L(A[i]),)+A[i+1:]) for i,j in enumerate(indices) if j<4)
    return rank,total


def check():
    subset=list(product((1,-1),(-1,1)))
    vtx=[a+b for a,b in product(subset,subset)]
    N=65540
    c=F(N*N-1,N*N+1);d=F(2*N,N*N+1)
    weights=[]
    for row in vtx:
        s,t,u,v=row
        r,z=degree(row,1,0)
        assert r==(128-64*s*t)*(128-64*u*v)
        expected=(t-s)*(128-64*u*v)+(v-u)*(128-64*s*t)
        assert z == 384*expected
        r,z=degree(row,c,d)
        assert r>0
        weights.append(z)
    assert not sum(weights)
    comparison=[]
    for I in range(1,65535):
        old=[k for k in range(16)if I>>k&1]
        if all(I>>(k&~bit)&1 for k in old for bit in (1,2,4,8)):
            comparison.append(sum(weights[k] for k in old))
    assert len(comparison) == 166 and max(comparison) < -294911
    print('95 PASS. 166 target-closed sets at a common nonzero rational angle.')
if __name__=='__main__':
    check()


def tags(s, i, q):
    return s*(1-3*i + (q if s == 1 else 0)), -(1-3*i), s*(1-3*i + (q if s == -1 else 0))


def det2(a):
    return a[0]*a[2] - a[1]**2


def adj(s, a):
    return a[2] + 2*s*a[1] + a[0]


def modular():
    p = 65539
    assert p % 4 == 3 and all(p % i for i in range(2, isqrt(p)+1))
    N = p+1
    assert (N**2-1) % p == 0 and (2*N-(N**2+1)) % p == 0
    data = list(product((1, -1), (0, 1), (4, -2)))
    for i, j in product(data, data):
        a, b = tags(*i), tags(*j)
        re = det2(a) - det2(b)
        im = det2([u+v for u,v in zip(a,b)]) - det2(a) - det2(b)
        assert (re*re+im*im) % p != 0
        if i[1]:
            assert (re*adj(i[0], b) - im*adj(i[0], a)) % p != 0
    print("95 PASS. All 64 modular determinants and 32 nonzero imaginary parts.")


if __name__ == "__main__":
    modular()
