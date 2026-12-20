"""Five-node divided differences and sharp examples for Z9-SIX.md. Use -B."""

import sympy as sp
from flint import fmpq as Q
from flint import fmpq_mpoly_ctx
from z9_shear import escape, lc, query, root, w

if not __debug__:
    raise RuntimeError("Enable assertions.")


def reduced_test_polynomials():
    # Work first with independent coefficients of the sparse degree-eight G.
    a, b, c, d, e, x = sp.symbols("a b c d e x")
    G = x**8 + a * x**5 + b * x**3 + c * x**2 + d * x + e
    r3 = 715 * a / 8064
    r = [
        1,
        0,
        0,
        r3,
        0,
        143 * b / 2048,
        715 * c / 12288 - r3**2,
        715 * d / 16384,
        715 * e / 32768,
        0,
        0,
    ]
    h = [1]
    for i in range(1, 12):
        h.append(
            sp.expand((-x * r[i - 1] - sum(h[j] * h[i - j] for j in range(1, i))) / 2)
        )
    assert not sp.expand(h[9] + 715 * x * G / 65536)
    U = sp.cancel(2 * h[10] / x)
    W = sp.cancel((2 * h[11] / x - h[10]) / x)
    assert not U.subs(x, 0)
    return [sp.Poly(sp.rem(f, G, x), x, a, b, c, d, e) for f in (U, W)]


def five_nodes():
    ctx = fmpq_mpoly_ctx.get(tuple(f"d{i}" for i in range(1, 6)))
    one, zero = ctx.constant(1), ctx.constant(0)
    X = [sum(ctx.gens()[:i], zero) for i in range(1, 6)]
    E = [one] + [zero] * 5
    for x in X:
        for i in range(5, 0, -1):
            E[i] += x * E[i - 1]
    s = E[1]
    g = s**2 - E[2]
    h = E[2] * g - E[3] * s + E[4]
    # Build s G from its factorization.
    G = [zero] * 9
    for j, f in enumerate((h, s * g, s**2, s)):
        for i, elementary in enumerate(E):
            G[5 - i + j] += (-1) ** i * elementary * f
    assert G[8] == s and not any(G[i] for i in (7, 6, 4))
    bases = [G[i] for i in (5, 3, 2, 1, 0)]

    def convert(F):
        # Replace a..e by their values and clear s^3. No division at repeated nodes.
        out = [zero] * 8
        for (i, *powers), coeff in F.terms():
            assert sum(powers) <= 3
            term = Q(str(coeff)) * s ** (3 - sum(powers))
            for poly, power in zip(bases, powers):
                term *= poly**power
            out[i] += term
        return out

    U, W = map(convert, reduced_test_polynomials())

    def val(F, x):
        return sum((f * x**i for i, f in enumerate(F)), zero)

    def diff(F, x, y):
        return sum(
            (
                f * sum((x**j * y ** (i - 1 - j) for j in range(i)), zero)
                for i, f in enumerate(F)
                if i
            ),
            zero,
        )

    # Every test is affine in r = 1/kappa, including the divided last test.
    assert Q(979, 1000) ** 2 < Q(24, 25) < Q(49, 50) ** 2
    for r in (Q(979, 1000), Q(49, 50)):
        lower = [u + r * v for u, v in zip(U, W)]
        upper = [u - r * v for u, v in zip(U, W)]
        slope = diff(upper, X[3], X[4])
        rows = [
            diff(lower, X[2], X[3]),
            diff(lower, X[3], X[4]),
            diff(upper, X[2], X[3]),
            val(upper, X[4]) - val(lower, X[3]),
            -(2 - r) * val(W, X[3]) + X[3] * slope,
            -W[0],
        ]
        assert [len(f) for f in rows] == [1360, 1365, 1360, 1820, 1820, 1820]
        for f in rows:
            assert all(c > 0 for c in f.coeffs())
            # d4 can be positive alone even when x3=0 and x4=x5.
            for i in range(4):
                sample = {j: int(i == j) for j in range(5)}
                assert f.subs(sample).leading_coefficient() > 0
        print("Positive coefficients at", r, [len(f) for f in rows])


def cubic_cases():
    escape()
    for sign in (-1, 1):
        a = -Q(715 * sign, 8064)
        h = root([1] + [0] * 11, [1, 0, 0, a, 0, 0, -a * a, 0, 0, 0, 0])
        assert h[9] == lc * w**6 * (w**3 - sign)
        U = 2 * (h[10] // w)
        V = 2 * (h[11] // w) - h[10]
        assert V[1] == a**3 / 2 and U[0] == V[0] == 0
        assert U[1] == U[2] == V[2] == V[3] == 0
        assert U[3] == -Q(40, 256) * a**2 and V[4] == -Q(50, 256) * a**2
        if sign == 1:
            assert abs(V(1)) + Q(21, 20) * abs(U(1)) < abs(V[1])


def example():
    r = [
        Q(i, 10**7)
        for i in (
            10**7,
            0,
            0,
            -531994,
            0,
            -5761524,
            7778403,
            -2779157,
            568833,
            45768,
            32917,
        )
    ]
    h = root([1] + [0] * 7 + [Q(787146, 10**7), 0, 0, 0], r)
    g = h[9] // w
    d = 3 * (4 * h[11] - 2 * w * h[10]) ** 2 - 50 * w**2 * h[10] ** 2
    assert h[9] == w * g and h[9][9] == lc and g[0] == -Q(8763, 10**6)
    assert not d[0] and not d[1] and d[2] == Q(3250586667, 25000000000000)
    assert not h[10][0] and not g.gcd(h[10]).degree()
    z = h[9].derivative() * d
    assert [query(g, i) for i in (1, w, z, w * z)] == [4, 4, -4, -4]
    print("Four positive simple roots, four negative contributions and a positive D2.")


if __name__ == "__main__":
    five_nodes()
    cubic_cases()
    example()
