"""All eight position counts, with either residue sign, at each of two true targets."""

import json
from itertools import product
from pathlib import Path

from flint import acb, acb_poly, arb, ctx
from flint import arb_mat as Mat
from flint import arb_poly as Poly

from scalar_67 import relaxed
from scalar_balls import norm


def square(X, u, v, h):
    r, s, x, y = X
    return [
        r * r,
        2 * r * x,
        2 * r * y,
        2 * s * x - u * s * s,
        2 * s * y - v * s * s,
        2 * x * y - h * s * s,
    ]


def eqs(z):
    u = z[0] - 2 * z[6]
    v = z[1] - 2 * z[7]
    h = z[2] - z[0] * z[7] - z[1] * z[6] + 2 * z[6] * z[7]
    j = u * v - 2 * h
    k = z[30]
    assert k > 0 and not any(0 in x for x in (u, v, h, j))

    # Replace X^4 by L and keep the lower two coefficients consistent.
    def ordered(base):
        r, s, x, y = base
        return [r, s, x - z[6] * s, y - z[7] * s]

    N = ordered(z[22:26])
    K = ordered(z[26:30])
    R = ordered([arb(1), *z[19:22]])
    L = Poly([0, 1])

    # The position at infinity would require mu(N,K) in mu(U,R)
    # after dropping the HX entry.  Test the five-column determinant.
    def product_class(left, right):
        other = square([a + b for a, b in zip(left, right, strict=True)], u, v, h)
        return [
            (other[i] - square(left, u, v, h)[i] - square(right, u, v, h)[i]) / 2
            for i in (0, 1, 3, 4, 5)
        ]

    cols = [product_class([arb(int(i == j)) for j in range(4)], R) for i in range(4)]
    assert 0 not in Mat([*cols, product_class(N, K)]).det()
    A0 = square([2 * x + L * y for x, y in zip(N, K, strict=True)], u, v, h)
    Q = square(K, u, v, h)
    P = square(R, u, v, h)
    p, a, b, c, d, e = [
        w + (L * L - 4 * k) * (r - q) for w, r, q in zip(A0, P, Q, strict=True)
    ]
    assert 0 not in p[1] ** 2 - 4 * p[0] * p[2]
    D = (
        a**4 * d * j
        + a**2
        * p
        * (
            c * c * (v * j)
            + c * d * (2 * u * (3 * h - u * v))
            - c * e * (2 * j)
            + d * d * u**3
            - d * e * (2 * u**2)
        )
        + 4 * c * p**2 * (c * h - e * u) ** 2
    )
    assert 0 in D[10] and 0 not in D[9]
    D = D.truncate(10)
    A = a * a * j + 2 * p * u * (c * h - u * e)
    B = a * (d * u * u - c * j)
    W = (a * b - 2 * p * e) * A * A - 2 * h * p * p * B * B
    return [acb_poly(g) for g in (D, p, a, A, W)]


def count(z):
    D, p, a, A, H = eqs(z)
    roots = D.roots(tol=arb(2) ** -94, maxprec=550)
    assert len(roots) == 9
    positive = 0
    reals = 0
    true = 0
    centers = []
    eps = arb(2) ** -62
    for w in roots:
        # Numerical roots only propose disk centers. Rouche proves one root each.
        real = abs(w.imag.mid()) < eps
        r = acb(w.real.mid(), 0 if real else w.imag.mid())
        assert real or abs(r.imag) > eps
        assert all(abs(r - y) > 2 * eps for y in centers)
        centers.append(r)
        q = D(acb_poly([r, 1]))
        assert (
            abs(q[0]) + sum(abs(q[j]) * eps**j for j in range(2, 10)) < abs(q[1]) * eps
        )
        box = r + acb(arb(0, eps), arb(0, eps))
        assert 0 not in p(box) and 0 not in a(box) and 0 not in A(box)
        true += int(0 in H(box))
        if real:
            reals += 1
            assert 0 not in p(box).real
            if p(box).real > 0:
                positive += 1
    # The constructed two positions are genuine. No third disk can have a zero correction.
    assert true == 2
    return positive, reals


def certify(z, where=21):
    y = Mat(43, 1, [int(i == where) for i in range(43)])
    assert len(z) == 44 and z[14] == 0
    for _ in range(8):
        f, J, _ = relaxed("D", z, "T", balls=True)
        delta = (J.solve(f - y)).entries()
        delta.insert(14, arb(0))
        z = [(v - e).mid() for v, e in zip(z, delta, strict=True)]
    f, J, _ = relaxed("D", z, "T", balls=True)
    B = J.inv().mid()
    r = arb(2) ** -180
    x = [v + arb(0, r) if i != 14 else v for i, v in enumerate(z)]
    _, J, _ = relaxed("D", x, "T", balls=True)
    I = Mat([[int(i == j) for i in range(43)] for j in range(43)])
    assert (
        norm(B) < 2**18
        and norm(B * (f - y)) < arb(2) ** -380
        and norm(I - B * J) < arb(1) / 4
    )
    return x, count(x)


def run():
    if not __debug__:
        raise RuntimeError("enable assertions")
    ctx.prec = 650
    for where in [3, 21]:
        entries = json.loads(
            Path(__file__)
            .with_name(f"positions-{where}.json")
            .read_text(encoding="ascii")
        )
        us = []
        assert [(s, t) for s, t, _, _ in entries] == list(
            product(range(2, 10), (-1, 1))
        )
        for size, sgn, reals, raw in entries:
            z, (n, k) = certify([arb(x) / 10**15 for x in raw], where)
            assert size == n and k == reals
            h = z[2] - z[0] * z[7] - z[1] * z[6] + 2 * z[6] * z[7]
            assert h * sgn > 0
            assert all(abs(z[0] - a) > arb(2) ** -20 for a in us)
            us.append(z[0])
            print("X^44+X^" + str(where), size, sgn, reals, "u", z[0].str(8))
    print(
        "32 full contractions; all degree-nine disk checks; two true positions in every pencil."
    )
    print("PASS")


if __name__ == "__main__":
    run()
