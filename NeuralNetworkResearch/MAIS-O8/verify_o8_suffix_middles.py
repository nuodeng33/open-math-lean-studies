"""Rational tests for the mixed suffix criterion of SUFFIX-MIDDLES.md."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product

from verify_o8_bounded_offsets import add, cross, data, dot, mul, multitied
from verify_o8_isolated_sieve import classify
from verify_o8_persistent_short_windows import Ray, components


def check_positive(ties, cut, w, h0, u):
    # Minimize the oriented determinant over all subsets of positive ties.
    orient = dot(u, cross(h0,ties[0][0]))
    for x, _ in ties[cut:]:
        f = lambda g: orient*dot(u,cross(g,x))
        assert dot(h0,x)>0 and f(h0)+sum(min(0,w(z)*f(z)) for z, _ in ties[cut:])>0, 'positive'


def certificate(L, e, u, sign=1):
    """Use sign on labels and readout together. Return graph and exception counts."""
    D = data(L)
    w = lambda x: e.numerator + int(x[2] == L)*L*(e.denominator-e.numerator)
    strict = [(x, sign*y) for x,y in D if dot(x,u) > 0]
    ties = sorted((x, sign*y) for x,y in D if dot(x,u) == 0)
    if ties[0][1] > 0:
        ties.reverse()
    assert strict and {y for x,y in ties} == {-1, 1}
    X = [x for x,y in ties]
    d = len(X)
    Z, P = X[0], X[-1]
    cut = sum(y < 0 for x,y in ties)
    assert [y for x,y in ties] == [-1]*cut+[1]*(d-cut)
    for x in X[1:-1]:
        assert not any(cross(add(P,mul(-1,Z)),add(x,mul(-1,Z))))
    h0 = tuple(sum(w(x)*y*x[k] for x,y in strict) for k in range(3))
    assert dot(u,h0) == 0
    F = (1 << d)-1
    neg = (1 << cut)-1
    pos = F ^ neg
    low = [(1 << j)-1 for j in range(d)]
    suffixes = [F ^ m for m in low]
    upper = [m for m in suffixes if m & pos != pos]
    starts = low + upper
    masks = low + suffixes
    h = {m: tuple(h0[k]+sum(w(x)*y*x[k] for j,(x,y) in enumerate(ties)
                            if m >> j & 1) for k in range(3)) for m in masks}
    a = {m: tuple(dot(x,h[m]) for x in X) for m in masks}
    p = next(i for i in (1,2) if P[i] != Z[i])
    for m in masks:
        b = Q(h[m][p]-P[p]*h[m][0], P[p]-Z[p])
        assert b > 0 and b+h[m][0] > 0, 'exterior'
        assert h[m] == add(mul(b+h[m][0],P), mul(-b,Z))
        assert all(v > 0 or (m & pos != pos and m >> j & 1)
                   for j,v in enumerate(a[m])), 'projections'
    mu = min(dot(h[m],h[n]) for m,n in product(masks,repeat=2))
    assert mu > 0, 'product'
    assert all(any(cross(h[m],h[F])) for m in starts), 'independence'
    rho = (max(Q(dot(P,x),dot(Z,x)) for x in X[:cut])
           + min(Q(dot(P,x),dot(Z,x)) for x in X[cut:])) / 2
    J = add(P,mul(-rho,Z))
    assert all(y*dot(J,x) > 0 for x,y in ties)
    assert all(dot(J,v) > 0 for v in h.values()), 'separator'
    assert all(a[m][-1] < a[F][-1] for m in low if m), 'top'
    if a[0][-1] >= a[F][-1]:
        b = Q(h[F][p]-P[p]*h[F][0], P[p]-Z[p])
        assert 6*b*(a[0][0]-a[F][0]) < mu, 'zero entry'
    for m in upper:
        if all(a[m][i] >= a[F][i] for i in range(d) if not m >> i & 1):
            assert 6*dot(h[F],add(h[F],mul(-1,h[m]))) < mu, 'entry'
    # Candidate strict enlargements of the middle suffix.
    bad = [(n,m) for n in suffixes if n != F for m in [0]+upper
           if n != m and m & n == m and
           any(a[n][j] <= a[m][j] for j in range(cut) if not n >> j & 1)]
    if bad:
        assert len(bad) == 1, 'suffix'
        n,m = bad[0]
        assert n == F-1 and n & neg and m == max(upper), 'last'
        assert all(a[m][j] > a[l][j] for l in (n,F) for j in range(d)), 'trap'
    check_positive(ties,cut,w,h0,u)

    thresholds = {Q(0),Q(1)}
    for m in starts:
        for i in range(d):
            q=Q(a[m][i],a[F][i])
            if 0<q<1: thresholds.add(q)
    counts = Counter()
    for q in sorted(thresholds):
        # count components at changes, compare word bounds with parameter upper endpoint.
        edges={m:[n for n in starts if all( not ((m^n)>>i & 1) or
                       (a[m][i]-q*a[F][i]) * (1 if n>>i&1 else -1) >= 0
                       for i in range(d))] for m in starts}
        for g in components(edges):
            if len(g)*q**4 < 1:
                counts['volume'] += 1
                continue
            if len({m&neg for m in g}) == 1:
                counts['potential'] += 1
                continue
            if len(g)==2 and len({m&pos for m in g}) == 1:
                counts['scalar'] += 1
                continue
            if g=={0,1,3} and cut>=2:
                counts['triple'] += 1
                T = X[1]
                rho0=Q(dot(P,T),dot(Z,T))
                sf = a[F][-1]-rho0*a[F][0]
                assert sf>0
                cap=max((a[m][-1]-rho0*a[m][0])/sf for m in g)
                lam=Q(P[p]-Z[p],T[p]-Z[p])
                assert 0<cap<1 and a[1][0]>cap*a[F][0] and a[0][-1]>cap*a[F][-1], '3class'
                end=cap**2*(a[0][-1]-cap*a[F][-1])
                begin=Q(3,4)**2*(a[0][-1]-Q(3,4)*a[F][-1])
                assert min(begin,end)+lam*(a[3][1]-cap*a[F][1])>0,'m3'
                continue
            assert False, ('ord',q,g)
    return d, cut, len(thresholds), counts, bad


class Signed(Ray):
    """Use the finite windows on the additional ray with a signed empty mask."""
    def __init__(self):
        self.L, self.u = L, u = 8, (17,-1,-2)
        D = data(L)
        w = lambda x: 2+8*int(x[2]==L)
        strict = [(x,y) for x,y in D if dot(x,u)>0]
        ties = sorted(((x,y) for x,y in D if dot(x,u)==0), key=lambda t:t[0][2])
        self.X = X = [x for x,y in ties]
        assert [y for x,y in ties] == [-1,1,1,1]
        Z,P = X[0],X[-1]
        assert X == [(1,7,5),(1,5,6),(1,3,7),(1,1,8)]
        h0 = tuple(sum(w(x)*y*x[k] for x,y in strict) for k in range(3))
        assert h0 == (10,-194,182) and dot(u,h0)==0
        self.end = 15
        masks = [0,1,3,7,8,12,14,15]
        self.h = h = {m: tuple(h0[k]+sum(w(x)*y*x[k] for j,(x,y) in enumerate(ties)
                                    if m >> j & 1) for k in range(3)) for m in masks}
        self.d = {m:tuple(dot(g,x) for x in X) for m,g in h.items()}
        assert self.d == {
            0: (-438,132,702,1272), 1: (-588,0,588,1176),
            3: (-456,124,704,1284), 7: (-342,240,822,1404),
            8: (42,672,1302,1932), 12: (156,788,1420,2052),
            14: (288,912,1536,2160), 15: (138,780,1422,2064)}
        assert min(self.d[14]+self.d[15]) > 0
        for m in masks:
            b = Q(h[m][2]-8*h[m][0],3)
            assert b > 0 and h[m][0]+b > 0 and h[m] == add(mul(h[m][0]+b,P),mul(-b,Z))
            assert self.d[m][-1]>0
        assert all(dot(h[m],h[n]) > dot(h0,h0) for m,n in product(masks,repeat=2) if m or n)
        assert all(any(cross(h[m],h[n])) for m,n in product(masks,repeat=2) if m!=n)
        check_positive(ties,1,w,h0,u)
        self.pairs = [(x,y) for x,y in product(masks,repeat=2) if self.step(x,y,1)]


def signed_test():
    ray = Signed()
    def ordinary(l,r,depth):
        if depth<6 or ray.graph(l,r):
            assert depth<15,(l,r,ray.graph(l,r))
            return ordinary(l,(l+r)/2,depth+1)+ordinary((l+r)/2,r,depth+1)
        return 1

    intervals = ordinary(Q(0),Q(1),0)
    assert intervals == 64
    print("signed case, ordinary intervals", intervals)
    remaining=[]
    for g,adj in ray.graph(Q(1),Q(1),True):
        vertices={x for x in g if x[0]!=14}
        edges={x:[y for z,y in adj if z==x and y in vertices] for x in vertices}
        for comp in components(edges):
            remaining.append(comp)
            for m,n in comp:
                assert not n&1 and (not m&1 or (m,n)==(1,0))
                for j in range(4):
                    if (m^n)>>j & 1:
                        assert bool(n>>j&1) == (j>0)
                for z,t in edges[m,n]:
                    if (z,t) not in comp:
                        continue
                    for j in range(4):
                        if (n^z)>>j&1:
                            assert bool(z>>j&1)==(j==0)
    assert remaining == [{(8,8),(8,14),(0,0),(0,12),(12,12),(8,12),(1,0),(0,8),(12,14)}]
    print("signed case, near",sorted(remaining[0]))


def main():
    for L in (7,8):
        D = data(L)
        probe = (1,(L+1)//2,0)
        roots = multitied(L)[2]
        cases = Counter()
        stats = Counter()
        for e in sorted(roots):
            for u in sorted(roots[e]):
                if dot(probe,u)<0:
                    continue
                kind = classify(u,e,L,D)
                if kind != 'other':
                    cases[kind] += 1
                    continue
                if (L,e,u) == (8,Q(2,3),(17,-1,-2)):
                    signed_test()
                    cases['signed window'] += 1
                    continue
                d, cut, endpoints, counts, bad = certificate(L,e,u)
                print(L,e,u,d,cut,endpoints,bad,dict(counts))
                stats.update(counts)
                stats['endpoints'] += endpoints
                cases['suffix'] += 1
        print(L,dict(cases),dict(stats))
        assert cases['suffix']=={7:12,8:19}[L]
        assert cases['signed window']==L-7
        assert sum(cases.values()) == {7:145,8:241}[L]
        assert stats['endpoints'] == {7:274,8:425}[L]


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
