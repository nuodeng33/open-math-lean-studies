"""Exact local tests for the two escape notes. No trajectory limit is inferred."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from random import Random

c = Counter()
rng = Random(719149)
L, B = 5, 11
X = [(1, p, q) for p in range(L + 1) for q in range(1, L + 1) if p != q]
v = (0, -1, 1)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def add(a, d, b):
    return tuple(x+d*y for x, y in zip(a, b))


def cone():
    for _ in range(600):
        s = rng.choice((-1, 1))
        u = tuple(s*k for k in (rng.randrange(-8, 9), -rng.randint(1, 4), rng.randint(1, 4)))
        a = s*rng.randint(1, 15)
        I = dot(u, u)-a*a
        t = s*dot(u, v)
        if not -4*B*B*t*t <= I <= Q(t*t, 8):
            continue
        tau = Q(1, 8*(2*B)**3*rng.randint(1, 10))
        mass = [rng.randint(1, 4) for x in X]
        h = (0, 0, 0)
        for x, w in zip(X, mass):
            if dot(u, x) > 0:
                h = add(h, Q(w if x[2] > x[1] else -w, sum(mass)), x)
        an = a+tau*dot(u, h)
        un = add(u, tau*a, h)
        tn = s*dot(un, v)
        In = dot(un, un)-an*an
        assert In-I == tau*tau*(a*a*dot(h, h)-dot(u, h)**2)
        assert In >= (1-tau*tau*dot(h, h))*I
        assert s*an > 0 and tn >= t and dot(un, un) <= 4*B*B*tn*tn
        assert -4*B*B*tn*tn <= In <= tn*tn/8
        du = add(un, -1, u)
        assert 4*((an-a)**2+dot(du, du)) <= tn*tn-t*t
        c['cone steps'] += 1
        c['strict progress'] += tn > t


def orientations():
    # Scale M=100. Use actual integer-coordinate pairs and their reverse order.
    band = [(x, y) for x, y in product(range(-101, 102), repeat=2)
            if x*y and 99**2 <= x*x+y*y <= 101**2 and x > y
            and (x*y < 0 or min(abs(x), abs(y)) < Q(100, 8))]
    for x, y in band:
        for b, a in band:
            assert x*a+y*b < 99*98
            c['excluded switches'] += 1


def excursions():
    # Follow genuine simultaneous row updates until return. All ordinary
    # uses have a matching label. Allow adversarial external inputs.
    for s in (-1, 1):
        for _ in range(100):
            u = (Q(1), Q(rng.randrange(-3, 4), 8), Q(rng.randrange(-3, 4), 8))
            a = s*Q(rng.randint(1, 6), 32)
            V = b = P = U = 0
            uses = Counter()
            errors = []
            for k in range(14):
                P = max(P, abs(a))
                h = (0, 0, 0)
                for x in rng.sample(X, 5):
                    w = Q(rng.randint(1, 4), 320)
                    y = 1 if x[2] > x[1] else -1
                    ordinary = y == s
                    if not ordinary:
                        U += w
                    z = dot(x, u)
                    if z <= 0:
                        continue
                    h = add(h, y*w, x)
                    if ordinary:
                        errors.append(uses[x]-z)
                        uses[x] += w*abs(a)
                        V += w*abs(a)
                        b += w*z
                        c['active uses'] += 1
                u, a = add(u, a, h), a+dot(u, h)
                if s*a <= 0:
                    c['returns'] += 1
                    break
            assert U <= 1
            assert max(errors, default=0) <= B*B*P*U
            assert V*V <= L**2*sum(d*d for d in uses.values())
            assert sum(d*d for d in uses.values()) <= 2*P*b+(2*B*B*U+1)*P*V
            c['excursions'] += 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("enable assertions")
    cone()
    orientations()
    excursions()
    print(dict(c))
    assert c['returns'] and c['strict progress'] and c['excluded switches']
