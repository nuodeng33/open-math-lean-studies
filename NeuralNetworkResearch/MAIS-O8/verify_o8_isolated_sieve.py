"""Sufficient all-length tests on the isolated rays of O8."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from verify_o8_bounded_offsets import cross, data, dot, intersect, mul, multitied, n2, sectors


def classify(u, eps, L, D):
    # Multiply every half weight by 2 L^2 times denominator(eps).
    def weight(x):
        return eps.numerator + int(x[2] == L)*L*(eps.denominator-eps.numerator)

    J = [(x, y) for x, y in D if dot(x, u) > 0]
    F = [(x, y) for x, y in D if dot(x, u) == 0]
    assert len(J) and len(F) >= 2
    h = tuple(sum(weight(x)*y*x[j] for x, y in J) for j in range(3))
    assert dot(u, h) == 0
    return classify_gradient(u, h, F, weight)


def classify_gradient(u, h, F, weight):
    labels = {y for _, y in F}
    if len(labels) == 1:
        # Minimize each linear determinant over all masks.
        base = mul(F[0][1], h)
        if min(dot(base, x) for x, y in F) > 0:
            for s in (-1, 1):
                det = lambda g, x: s*dot(u, cross(g, x))
                if all(det(base, x)+sum(min(0, weight(z)*det(z, x)) for z, _ in F) > 0
                       for x, _ in F):
                    return 'one label'
        return 'other'
    if all(y*dot(h, x) > sum(weight(z)*dot(z, x) for z, t in F if y != t)
           for x, y in F):
        return 'signed'
    if len(F) == 2:
        for (P, s), (Z, _) in (F, F[::-1]):
            g = mul(s, h)
            pp, pz, zz = n2(P), dot(P, Z), n2(Z)
            p0, z0 = dot(g, P), dot(g, Z)
            if (p0*zz > z0*pz and p0*pz > z0*pp
                    and p0 > weight(Z)*pz and z0 > weight(Z)*zz
                    and weight(P)*pp > weight(Z)*pz):
                return 'co-directed'
    return 'other'


def single(L, D):
    # Work with the affine coordinate eH+L(1-e)T, H the
    # unweighted oriented strict sum and T the oriented top sum.
    X = [x for x, _ in D]
    constant, varying = set(), []
    for i, (x, y) in enumerate(D):
        for J in sectors(X, i):
            if not J or len({D[j][1] for j in J}) < 2:
                continue
            H = tuple(sum(-y*D[j][1]*X[j][k] for j in J) for k in range(3))
            T = tuple(sum(-y*X[j][k] for j in J if X[j][2] == L) for k in range(3))
            N = n2(x)
            weight = int(x[2] == L)
            A, B = dot(H, x), dot(T, x)
            if (A < 0 and B <= 0) or (A > N and B >= weight*N):
                continue
            for sign in (-1, 1):
                C = [(A, B, False), (N-A, weight*N-B, False)]
                u, v = cross(x, H), cross(x, T)
                for j, z in enumerate(X):
                    if j == i:
                        continue
                    a = sign if j in J else -sign
                    l, t = a*dot(u, z), a*dot(v, z)
                    if l <= 0 and t <= 0:
                        break
                    C.append((l, t, True))
                else:
                    I = intersect([(Q(L*b), Q(a-L*b), strict) for a, b, strict in C])
                    if I is None:
                        continue
                    if T[0] or weight:
                        varying.append((I, x, H, T))
                        continue
                    alpha = Q(A, N)
                    ratio = Q(N*N, n2(H)*N-A*A)
                    constant.add((x[1:], str(alpha), ratio))
    return sorted(constant), sorted(varying)


def sieve(L, detail=False):
    D = data(L)
    n, support, roots, persistent = multitied(L)
    probe = (1, (L+1)//2, 0)
    counts = [Counter(), Counter()]
    gaps = [[], []]
    for eps, rays in sorted(roots.items()):
        for u in sorted(rays):
            kind = classify(u, eps, L, D)
            for j in (0, 1):
                if j and dot(u, probe) < 0:
                    continue
                counts[j][kind] += 1
                if kind == 'other':
                    gaps[j].append((eps, u))
    cutoff = Q(L, L+(L**2+1)*(1+2*L**2))
    assert all(e >= cutoff for e in roots)
    print('length', L, 'cross-product rays', n, 'isolated parameters', len(roots))
    print('persistent directions', sorted(persistent))
    for j, name in enumerate(('all probes', 'nonnegative probe')):
        bad = {e for e, u in gaps[j]}
        print(name, dict(counts[j]), 'untreated diversities', len(bad),
              'first', min(bad) if bad else None)
        if detail:
            for e, u in gaps[j]:
                print(name, e, u)
    ordinary = [u for u in persistent if classify(u, Q(1), L, D) == 'other']
    print('separate persistent cases at unit diversity', ordinary)
    if L in range(7, 12):
        assert not {Q(1, 50), Q(1, 5)} & {e for e, u in gaps[0]}
        assert Q(1) not in {e for e, u in gaps[1]}
    return counts, gaps, persistent


def constant_tests():
    for L in range(4, 120):
        grid = sum((1+L*c)*min(L-c+1, 2*c-L) for c in range(1, L))
        n, j = divmod(L, 3)
        assert 2*grid == (3*n**4+15*n**3-15*n**2+5*n-2,
                          3*n**4+19*n**3+6*n**2+4*n,
                          3*n**4+23*n**3+23*n**2+9*n)[j] > 0
    for L, u in ((5, (9, -1, -4)), (11, (44, -3, -5)), (11, (54, -4, -7))):
        assert all(x[2] < L for x, y in data(L) if dot(x, u) >= 0)
        assert classify(u, Q(1), L, data(L)) == 'co-directed'


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    opt = argparse.ArgumentParser(description=__doc__)
    opt.add_argument('--length', type=int)
    opt.add_argument('--detail', action='store_true')
    args = opt.parse_args()
    constant_tests()
    for L in (range(7, 12) if args.length is None else [args.length]):
        if L < 4:
            raise ValueError('L must be at least 4')
        counts, gaps, persistent = sieve(L, args.detail)
        c, v = single(L, data(L))
        print('constant slopes', [(x, f) for x, f, ratio in c])
        print('top-dependent sector intervals', len(v), 'first', v[0][0][0] if v else None)
        if args.detail:
            for interval, x, H, T in v:
                print('sector', x, interval)
        if L in range(7, 12):
            expected = [Q(29, 75), Q(24, 73), Q(333, 1216), Q(51, 182), Q(88, 353)]
            assert v[0][0][0] == expected[L-7]
