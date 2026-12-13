"""Exact local checks for the residual perturbation and movement notes."""
from collections import Counter
from fractions import Fraction as Q
from random import Random

rng = Random(223579)
counts = Counter()


def perturbations():
    for _ in range(560):
        # Rational square roots permit completely exact distance comparisons.
        a = [Q(rng.randrange(1, 65), 256) for _ in range(12)]
        b = [Q(rng.randrange(1, 65), 256) for _ in a]
        sq = sum((s-t)**2 for s, t in zip(a, b))
        l1 = sum(abs(s*s-t*t) for s, t in zip(a, b))
        assert sq <= l1 and l1*l1 <= 4*sq
        assert all(s*s <= 2*t*t+2*(s-t)**2 for s, t in zip(a, b))
        counts['root comparisons'] += 1
        g, h = Q(rng.randrange(1, 100), 9), Q(rng.randrange(1, 100), 7)
        K = rng.randint(1, 200)
        e = rng.randint(1, 30)*l1
        assert K*(g+e)*e <= g*g/16+(4*K*K+K)*e*e
        lamroot = 1000*K
        assert K*h*(g+e)/lamroot <= g*g/16+e*e+5*K*K*h*h/lamroot**2
        counts['center and hidden bounds'] += 1


def residuals():
    # Full margin equals (w+l+b)*log(2). Use log(2)<1 for upper bounds.
    for w in range(1, 201):
        for u in (-((w-1)//2), 0, (w-1)//2):
            ref = 1/(1+Q(2)**(w+u))
            assert w*ref <= 1
            for b in (-10, -3, -1, 0, 1, 4, 10):
                actual = 1/(1+Q(2)**(w+u+b))
                assert max(actual/ref, ref/actual) <= 2**abs(b)
                assert abs(actual-ref) <= (2**abs(b)-1)*actual
                if w >= 64 or w*abs(actual-ref) <= 1:
                    assert w*actual <= 2
                    counts['large gate bounds'] += 1
                counts['logistic comparisons'] += 1


def movements():
    for L in (4, 6, 11, 22):
        inputs = [(1, p, c) for p in range(L+1) for c in range(1, L+1) if p != c]
        for _ in range(80):
            h = [0, 0, 0]
            R = 0
            for _, p, c in rng.sample(inputs, 10):
                r = Q(rng.randint(1, 16), 160)
                R += r
                s = 1 if c > p else -1
                h = [v+s*w*r for v, w in zip(h, (1, p, c))]
            assert h[2]-h[1] >= R
            assert R*R/2 <= sum(v*v for v in h) <= (2*L+1)**2*R*R
            counts['movement projections'] += 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    perturbations()
    residuals()
    movements()
    print(dict(counts))
    assert all(counts.values())
