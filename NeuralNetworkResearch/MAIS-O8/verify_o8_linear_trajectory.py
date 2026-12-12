"""Finite algebra for MIXED-LINEAR-TRAJECTORY. No realization of words."""
from fractions import Fraction as F
from itertools import product

import mpmath as mp
import sympy as sp

from verify_o8_complementary_blocks import tangent


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def signs():
    rays = [(48, -5, -16), (118, -9, -25)]
    ties = [(1, 0, 3), (1, 2, 4)]
    xs = [(1, p, c) for p in range(6) for c in range(1, 6) if p != c]
    assert [dot(r, (1, 0, 1)) for r in rays] == [32, 93]
    for on in (False, True):
        active = [x for x in xs if dot(x, rays[0]) > 0 or on and x == ties[0]]
        for r in rays:
            coeff = sum(F(dot(x, ties[0])*max(0, dot(x, r)), 2) for x in active)
            assert coeff >= 2*dot(r, (1, 0, 1))
    G = tangent(0, 0)
    W = tangent(-1, 0)-G
    J = tangent(0, 1)-G
    changes = 0
    for s, k, x, y in product((-1, 1), (-1, 2), range(-2, 3), range(-3, 4)):
        initial = W*x+J*y
        final = W*(x-s)+J*(y+k)
        assert tangent(s, k)+initial-final == G
        changes += 1
    return changes


def inverse_series():
    # Prescribed linear products and inhomogeneities. Verify all steps
    # against the defining inverse-product formula, truncating at time 16.
    I = sp.eye(6)
    C, H, J = sp.symbols("c p q")
    t = sp.Rational(1, 1024)
    # Use rational coordinates E,F,Y,Z as in the contact rank note.
    A = sp.diag(1, 1, sp.sqrt(sp.Rational(517, 2)), sp.sqrt(sp.Rational(2090, 3)),
                1/sp.sqrt(21), 1/sp.sqrt(sp.Rational(5, 2)))
    masks = [(1, 2), (-1, -1), (-1, -1), (1, 2)]*4
    mats, errors = [], []
    for i, (s, k) in enumerate(masks):
        M = I+t*A*tangent(s, k).subs({C: 2, H: 5, J: 9})*A.inv()
        assert all(z.is_Rational for z in M)
        mats.append(M)
        errors.append(t*(1-30*t)**(2*i)*sp.Matrix([i % 3-1, 2, 1, -1, 3, -2]))
    n = len(masks)
    v = [sp.zeros(6, 1) for _ in range(n+1)]
    for i in range(n):
        Q = I
        for k in range(i, n):
            Q = mats[k]*Q
            v[i] += Q.inv()*errors[k]
    X = sp.Matrix([1, 2, 3, 4, 0, 0])
    for i in range(n):
        Y = X+v[i]
        X = mats[i]*X+errors[i]
        assert X+v[i+1] == mats[i]*Y
    for i in range(0, n, 2):
        direct = sum(e[5] for e in errors[i:])
        transport = t*sum(masks[k][0]*(v[k][0]-v[k+1][0])
                          for k in range(i, n, 2))
        assert v[i][5] == direct+transport
        assert direct < 0 and v[i][5] < 0
    return n


def heights():
    mp.mp.dps = 120
    count = 0
    # Positive Perron modes on actual endpoint Grams in t units.
    for a, b in product((0, 4, 8, 20, 65, 120), repeat=2):
        h, k = mp.mpf(2)**(-a), mp.mpf(2)**(-b)
        H, C, J = 1184*h*h, 4273*h*k, 19803*k*k
        l, r = mp.sqrt(mp.mpf(517)/2), mp.sqrt(mp.mpf(2090)/3)
        G = mp.matrix([[H, C, l, 0], [C, J, 0, r], [l, 0, 0, 0], [0, r, 0, 0]])
        values, vectors = mp.eigsy(G)
        x, y = abs(vectors[0, 3]), abs(vectors[1, 3])
        lam = values[3]
        assert x*y > 0 and lam >= r-mp.mpf("1e-90")
        assert abs(C*y/x-(lam-H-l*l/lam)) < mp.mpf("1e-40")
        S = h*x+k*y
        P = x*S
        R1, R2 = P+h*(x*x+y*y), y*S+k*(x*x+y*y)
        assert k*x <= 100*S
        assert C*R2 <= 100000*R1
        assert R1 <= 100000*(1+1/k**2)*P
        count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("first-order coordinate changes", signs())
    print("exact linear trajectory steps", inverse_series())
    print("height and mode comparisons", heights())
