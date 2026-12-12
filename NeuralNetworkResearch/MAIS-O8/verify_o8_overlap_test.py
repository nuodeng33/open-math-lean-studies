"""TWO-INPUT-OVERLAP.md. Rational local work and excursion checks."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from random import Random

rng = Random(345721)
counts = Counter()


def test_work(a, inputs, H, pair):
    p = len(a)
    gamma = Q(1, 10*H**2)
    alpha = Q(1, 20*H**2)
    g = [Q(0) for _ in a]
    d = X = P = Q(0)
    marked = set()
    deep = [Q(0) for _ in a]
    data = []
    for y, z, b in inputs:
        v = [x*t*y for x, t in zip(a, z)]
        m = sum(v)
        data.append((m, v, z, b))
        for j, t in enumerate(z):
            g[j] += y*b*t
            if t > 0:
                d += a[j]**2*b
                if t >= gamma*abs(a[j]):
                    deep[j] += b
                    if m <= 1:
                        marked.add(j)
    e = sum(x*x*r*r for x, r in zip(a, deep))
    q = sum(x*x for x in g)
    W = sum(x*t for x, t in zip(a, g))
    assert W == sum(m*b for m, v, z, b in data)
    other = set(range(p))-marked
    comparable = pair and len(marked) == 1 and abs(a[min(other)]) <= 2*abs(a[min(marked)])
    wrong = {l for l in marked if any(
        m < 0 and v[l] < 0 and z[l] > H*abs(a[l]) for m, v, z, b in data)}
    bad = set()
    for m, v, z, b in data:
        if m <= 1 or not any(z[j] > 0 for j in other):
            continue
        if not comparable:
            P += m*b
        if not pair and any(v[j] > H*H*m for j in other):
            return
        for l in marked:
            if v[l] > m/(4 if pair else 4*p) and b*z[l]**2 > H*H*m:
                bad.add(l)
    if not pair and wrong and bad:
        return
    if pair and len(marked) == 1 and not comparable and wrong & bad:
        X = sum(b*max(0, -m) for m, v, z, b in data)
        counts["exceptions"] += 1
    ell = min(b for _, _, b in inputs)
    # The theorem uses a common positive lower bound on nonlight
    # residuals. Here even light weights are at least ell.
    assert sum(a[l]**2 for l in marked)*ell**2 <= e
    assert sum(x*x*r for x, r in zip(a, deep)) <= 5*H**2*e/ell**2+H**2*P
    assert W+10*p*(H**2+1/alpha)*e/ell**2+alpha*q+gamma*d+X >= P/2
    counts["pairs" if pair else "general"] += 1
    counts["comparable"] += comparable
    counts["positive light term"] += P > 0
    counts["negative work"] += W < 0
    counts["nonzero marked cost"] += any(a[l] for l in marked)


def work():
    for p, H in product((2, 3, 6), (1, 3, 12)):
        values = (Q(0), Q(1, 100*H), Q(H, 3*p), Q(H, p))
        heights = (-1, 0, Q(1, 1000*H), 1, 10, H*12, H**2*10000)
        for _ in range(110):
            a = [rng.choice((-1, 1))*rng.choice(values) for j in range(p)]
            inputs = [(rng.choice((-1, 1)),
                       [max(0, rng.choice(heights)) for j in a],
                       Q(1, 10+i)) for i in range(5)]
            test_work(a, inputs, H, p == 2)
    for H in (1, 3, 9, 30):
        a = [Q(H, 2), -Q(1, 100*H)]
        inputs = [(-1, [Q(2), 100*H*(H+2)], Q(1, 10)),
                  (1, [0, H], Q(1, 4))]
        test_work(a, inputs, H, True)


def rises():
    for x0, x1, H, M, u, gap in product(
            (Q(1, 2), Q(1), Q(21, 20)), (Q(4, 3), Q(5, 3), Q(42, 25)),
            (1, 2, 10), (Q(1, 10000), Q(1, 3)), (Q(11), Q(50), Q(10**6)),
            (Q(101, 100), Q(109, 100))):
        M *= H
        z = u/(x1*M)
        mu = Q(1, 10000*H**2)
        early = x0*M*(z+mu*M)-(u-gap)+mu*M*M
        assert u > 10*gap and early < 0
        assert z-mu*M > x0*M/(10*H**2)
        assert x1**2-x0**2 > mu
        counts["rise inequalities"] += 1
    for H, K in product((1, 5, 10**12), (2, 7, 10**6)):
        N = 17*H**4*K**2
        eta = Q(1, 17**5*H**18*K**8)
        assert eta*H**2*N**4 <= Q(1, 17)
        assert eta*N <= Q(1, 17**4*H**2)
        assert eta*H**4*N <= K**2
        counts["powers"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    work()
    rises()
    assert counts["exceptions"] >= 4 and all(counts.values())
    print(dict(counts))
