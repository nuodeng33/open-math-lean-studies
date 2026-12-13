"""Exact finite checks for TIED-MASK-POTENTIAL.md. No floating point."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product


def dot(u, v):
    return sum(x*y for x, y in zip(u, v))


def mul(a, x):
    return tuple(a*v for v in x)


def total(*args):
    return tuple(sum(t) for t in zip((0, 0, 0), *args))


def sub(x, y):
    return total(x, mul(-1, y))


def cross(x, y):
    a, b, c = x
    d, e, f = y
    return b*f-c*e, c*d-a*f, a*e-b*d


def label(x):
    assert x[1] != x[2]
    return 1 if x[1] < x[2] else -1


def subsets(xs):
    for k in range(len(xs)+1):
        for subset in combinations(xs, k):
            yield frozenset(subset)


def grid(L):
    return [(1, p, c) for p in range(L+1) for c in range(1, L+1) if p != c]


def example(L, u):
    xs = grid(L)
    t = sum(max(0, dot(x, u)) for x in xs if x[2] == L)
    r = -sum(label(x)*max(0, dot(x, u)) for x in xs)
    assert t > 0 and r >= 0 and dot(u, (1, (L+1)//2, 0)) >= 0
    weights = {x: t+r*int(x[2] == L) for x in xs}
    h0 = total(*(mul(weights[x]*label(x), x) for x in xs if dot(x, u) > 0))
    f = {x: weights[x] for x in xs if not dot(x, u)}
    assert dot(h0, u) == 0
    return h0, f, Fraction(L*t, L*t+r)


def signs(h0, f):
    pos = [x for x in f if label(x) > 0]
    neg = [x for x in f if label(x) < 0]
    assert pos and neg
    hi = total(h0, *(mul(f[x], x) for x in pos))
    lo = sub(h0, total(*(mul(f[x], x) for x in neg)))
    return all(dot(lo, x) > 0 for x in pos) and all(dot(hi, x) < 0 for x in neg)


def check(u, h0, f, counts):
    assert signs(h0, f)
    pos = [x for x in f if label(x) > 0]
    neg = [x for x in f if label(x) < 0]
    v = cross(u, h0)
    if dot(pos[0], v) < 0:
        v = mul(-1, v)
    assert all(dot(x, v) > 0 for x in f)
    masks = list(subsets(f))
    h = {m: total(h0, *(mul(label(x)*f[x], x) for x in m)) for m in masks}
    for m, g in h.items():
        assert all(label(x)*dot(g, x) > 0 for x in f)
        assert all(dot(g, k) >= dot(h0, h0)+bool(m) for k in h.values())
        counts['masks'] += 1

    for s in (-1, 1):
        # Scale the barrier by ||v|| and retain the unnormalized axes.
        e = mul(s, h0)
        slope = min(Fraction(dot(x, v), dot(x, e)) for x in f if label(x) == s)
        ell = sub(mul(slope, e), v)
        assert all(dot(x, ell) <= 0 for x in f)
        assert all(dot(mul(s, g), ell) > 0 for g in h.values())

        def mask(w):
            return frozenset(x for x in f if dot(x, w) > 0)

        # Linear part of (6) at unit first amplitude and second amplitude 2/3.
        # The update uses the actual mask both times.
        for i, j in product(range(-12, 13), repeat=2):
            w = total(mul(Fraction(i, 5), e),
                      mul(Fraction(j, 5*max(map(abs, u))), v))
            if any(dot(x, w) == 0 for x in f):
                continue
            m = mask(w)
            k = mul(s, h[m])
            w1 = total(w, k)
            n = mask(w1)
            jump = sub(mul(s, h[n]), k)
            assert jump == total(*(mul(f[x], x) for x in m ^ n))
            p, z = dot(e, w), dot(v, w)
            phi = max(0, slope*p)-z
            if phi <= 0:
                continue
            if p < 0 and m:
                assert -dot(v, w1) > phi
                counts['one step'] += 1
                continue
            w2 = sub(w1, mul(Fraction(2*s, 3), h[n]))
            gain = max(0, slope*dot(e, w2))-dot(v, w2)-phi
            if p >= 0:
                assert dot(k, w) >= 0 and gain > 0
                counts['positive projection'] += 1
            elif n:
                assert gain > 0
                counts['entry'] += 1
            else:
                assert gain >= 0
                counts['empty pair'] += 1

    # All possible unsigned missing sums. Test the two coordinate
    # differences of the potential against the displacements in (8).
    sums = lambda part: [total(*(mul(f[x], x) for x in s)) for s in subsets(part)]
    xs, ys = sums(pos), sums(neg)
    hf = h[frozenset(f)]
    for x, y in product(xs, ys):
        if any(total(x, y)):
            assert any(cross(sub(hf, x), total(hf, y)))
            counts['independent pairs'] += 1
    for q, d in ((1, 17), (1, 2), (96, 97)):
        # P multiplied by 2d, with ratio q/d.
        def potential(x, y):
            return (d*(dot(x, x)+dot(y, y))+2*q*dot(x, y)
                    -2*(d-q)*dot(hf, sub(x, y)))

        for x, y, u1, v1 in product(xs, ys, xs, ys):
            dx, dy = sub(u1, x), sub(v1, y)
            inc1 = sub(mul(d, sub(hf, x)), mul(q, total(hf, y)))
            inc2 = sub(mul(q, sub(hf, u1)), mul(d, total(hf, y)))
            p, t, r = potential(x, y), potential(u1, y), potential(u1, v1)
            assert t-p == d*dot(dx, dx)-2*dot(dx, inc1)
            assert r-t == d*dot(dy, dy)-2*dot(dy, inc2)
            if dot(dx, inc1) < 0 and dot(dy, inc2) < 0:
                assert p < t < r
                counts['two strict gains'] += 1
            counts['potential tests'] += 1


def family(r):
    n = r*(r+1)
    b = (2*r+1)*n
    L = 4*(r+1)*(2*r+1)
    u = (-b, r+1, r)
    assert dot(u, (1, (L+1)//2, 0)) > 0 and r*L > b
    # Subtract the nonpositive triangle from the full signed sum.
    excluded = [(1, p, c) for p in range(b//(r+1)+1)
                for c in range(1, (b-(r+1)*p)//r+1) if p != c]
    f = {x for x in excluded if dot(u, x) == 0}
    assert f == {(1, n+r*j, n-(r+1)*j) for j in range(-r-1, r) if j}
    assert len(f) == 2*r
    value = L*(L**2-1)//6
    full = (L, -value, value+L*(L+1)//2)
    active = sub(full, total(*(mul(label(x), x) for x in excluded)))
    top = (L, L*(L-1)//2, L**2)
    t, m = dot(u, top), -dot(u, active)
    h0 = total(mul(t, active), mul(m, top))
    assert min(t, m) > 0 and dot(h0, u) == 0
    assert signs(h0, {x: t for x in f})
    if r <= 3:
        assert example(L, u) == (h0, {x: t for x in f}, Fraction(L*t, L*t+m))


def main():
    counts = Counter()
    for L, u in ((6, (32, -2, -5)), (8, (18, -1, -2)),
                 (9, (-9, 2, 1)), (14, (46, -2, -3))):
        h0, f, eps = example(L, u)
        if L == 6:
            assert eps == Fraction(6, 7)
        check(u, h0, f, counts)
        print('L', L, 'eps', eps, 'ties', len(f))
    for r in range(2, 13):
        family(r)
        counts['family'] += 1
    for key in ('one step', 'entry', 'positive projection', 'empty pair',
                'two strict gains', 'independent pairs'):
        assert counts[key] > 0, key
    print(dict(counts))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
