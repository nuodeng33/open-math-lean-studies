"""Actual moves on four-point words. No identification via equal signatures."""
from functools import cache
from itertools import product
from math import gcd, lcm


def word(n,*xs):
    assert len(xs) == 4 and sum(xs)%n == 0
    g = gcd(n,*xs)
    return n//g, tuple(sorted((x%n)//g for x in xs))


def transfer(w):
    n,e = w
    assert min(e)>0 and word(n,*e)==w

    def X(M,D,B):
        return word(M,D+B,D+B,-2*D,-2*B)

    def Z(M,D,B):
        h = M//2
        return word(M,h+D,B,-D,-h-B)

    def good(M,D,B):
        return D%(M//2) and B%(M//2) and (D+B)%M

    # Quadratic step, with optional immediate change of endpoint.
    for a,b in product(sorted(set(e)), repeat=2):
        if e.count(a)<2:
            continue
        M = 2*n
        for D in (-b,n-b):
            B = 2*a-D
            if not good(M,D,B) or X(M,D,B)!=w:
                continue
            yield 'XZ', Z(M,D,B)
            B1 = -n-B
            if good(M,D,B1):
                yield 'XZX', X(M,D,B1)
    if n%2==0:
        for a,b in product(e,repeat=2):
            if good(n,-a,b) and Z(n,-a,b)==w:
                yield 'ZX', X(n,-a,b)

    # Cubic quotient.
    M = lcm(6,n)
    q = M//6
    for c in sorted(set(x*(M//n) for x in e)):
        if (3*c)%M:
            T = word(M,c,c,c,-3*c)
            W = word(M,c,c,2*q-c,-2*q-c)
            if w==T:
                yield 'TW', W
            if w==W:
                yield 'WT', T

        # Quartic transfer, including its complex conjugate.
        for d in (q,-q):
            for a in (c,c-3*q):
                b = -2*d-a
                if not ((2*a)%M and (2*b)%M):
                    continue
                F = word(M,2*a,a,b,2*b)
                H = word(M,d,d,a+3*q,d-a)
                if w==F:
                    yield 'FH', H
                if w==H:
                    yield 'HF', F

    # Interpolation in a single indefinite space over Q(zeta_7).
    if w==word(14,3,9,9,21):
        yield 'E7', word(14,3,9,12,18)


@cache
def signature(w,L):
    n,e = w
    assert L%n == 0 and min(e)>0 and word(n,*e)==w
    s = tuple(sum(t*x%n for x in e)//n-2 for t in range(1,L) if gcd(t,L)==1)
    return tuple(abs(y) for y in s), min(s,tuple(-y for y in s))


@cache
def choices(w,E7):
    visited = {w:()}
    front = [w]
    for _ in range(6):
        group = []
        for x in front:
            for name,y in transfer(x):
                if (name=='E7' and not E7) or y in visited:
                    continue
                L = lcm(w[0],y[0])
                assert signature(y,L)[0]==signature(w,L)[0]
                visited[y] = visited[x]+((name,y),)
                group.append(y)
        front = group
        if not front:
            break
    return visited


def align(w,v):
    L = lcm(w[0],v[0])
    u,s = signature(w,L)
    r,t = signature(v,L)
    if u!=r:
        return None
    if s==t:
        return (),()
    for E7 in (False,True):
        candidates = []
        for x,y in product(choices(w,E7),choices(v,E7)):
            M = lcm(x[0],y[0])
            if signature(x,M)[1]==signature(y,M)[1]:
                p,q = choices(w,E7)[x],choices(v,E7)[y]
                candidates.append((len(p)+len(q),p,q))
        if candidates:
            return min(candidates)[1:]
    raise AssertionError((w,v))
