"""Certificate for every real value of the constant in a quartic square at degree 32.

Run from general-degree with python-flint and SymPy, with assertions on.
"""

import sympy as sp
from flint import fmpq as Q

import negative_a32 as na

j, g = sp.symbols("j g")


def rows():
    vs, E = na.acontrols()
    assert (j, g) == vs[:2]
    F, M, guards = na.build(E, vs)
    # For S += rho the only change in the last four rows is +rho * n
    # in row two. See the shift calculation in CONSTANT-SQUARE-32.
    N = sp.Poly(guards[0], *sp.symbols("C H b c tau r11 r7 r3"))
    assert N.total_degree() == 1
    bottom = [[N.coeff_monomial(key) for key in [*N.gens[:2], 1, *N.gens[2:]]]]
    L = M[[0, 2, 1, 3], :].col_join(sp.Matrix(bottom))
    assert L[4, 5] == -sp.S.Half
    assert all(L[4, i] == 0 for i in (4, 6, 7, 8))
    return F, L


def minors(M):
    L = na.cleared(M)
    pivot = na.det(L, [0, 1])
    data = []
    for i in (2, 3, 4):
        mult = sp.lcm([sp.denom(v) for v in M[i, :]])
        top = [L[[0, 1, i], [0, 1, k]].det().expand() for k in range(2, 9)]
        data.append((top, (mult * pivot).expand()))
    return pivot, data


def evaluate_rectangle(poly, x0, x1, y0, y1):
    lower = upper = 0
    assert 0 <= x0 <= x1 and 0 <= y0 <= y1
    for (i, k), value in sp.Poly(poly, j, g).terms():
        v = value * (-1) ** k
        u = v * x0**i * y0**k
        w = v * x1**i * y1**k
        lower += min(u, w)
        upper += max(u, w)
    return lower, upper


def definite(poly, rect):
    lo, hi = evaluate_rectangle(poly, *rect)
    assert lo > 0 or hi < 0
    return 1 if lo > 0 else -1


def pivot_nonzero(F, pivot):
    H = 2 * g - 2 * j**2 - 1
    pol = sp.exquo(pivot, H**3, j, g)
    assert pol.subs({j: 0, g: 0}) == 3
    # No root of the exact projection past j=1/3.
    R = sp.Poly(sp.resultant(F, pol, g), j)
    coeffs = R.to_field().shift(sp.Rational(1, 3)).all_coeffs()
    assert len(coeffs) == 67 and all(x * coeffs[0] > 0 for x in coeffs)
    # At 0<j<=1/3 the negative root satisfies -1/2<g<0.
    assert (
        sp.expand(
            F.subs(g, -sp.S.Half)
            + (4 * j**2 + 3) * (8 * j**6 + 2 * j**4 - 15 * j**2 - 6)
        )
        == 0
    )
    a, y = sp.symbols("a y")
    v = 0
    for (i, k), x in sp.Poly(pol, j, g).terms():
        assert i % 2 == 0 and i <= 12 and k <= 6
        v += (
            x
            * (-a / 2) ** k
            * (1 + a) ** (6 - k)
            * (y / 9) ** (i // 2)
            * (1 + y) ** (6 - i // 2)
        )
    co = sp.Poly(v, a, y)
    assert len(co.terms()) == 49 and min(co.coeffs()) == 3
    print(
        "K nonzero on the entire negative branch, 49 positive coefficients and 67 shifted projection coefficients"
    )


def check_crossing(F, data):
    (a, ad), (b, bd), _ = data
    proj = sp.Poly(sp.resultant(F, b[0], g), j)
    ints = [(x, y) for (x, y), m in proj.intervals(eps=sp.Rational(1, 10**17)) if y > 0]
    assert len(ints) == 5
    for i, (x, y) in enumerate(ints):
        # -g lies in [0,1] and F switches from negative to positive.
        l, r = sp.S.Zero, sp.S.One
        for _ in range(43):
            z = (l + r) / 2
            lo, hi = evaluate_rectangle(F, x, y, z, z)
            if lo > 0:
                r = z
            elif hi < 0:
                l = z
            else:
                break
        rect = x, y, l, r
        assert r - l < sp.Rational(1, 10**9)
        assert definite(F, (x, y, l, l)) < 0 and definite(F, (x, y, r, r)) > 0
        if i == 1:
            assert sp.Rational(1333, 10000) < x < y < sp.Rational(1334, 10000)
            assert definite(a[0], rect) * definite(ad, rect) == 1
        else:
            s = definite(b[0], rect) * definite(bd, rect)
            assert s == (1 if i == 0 else -1)
    # The endpoint signs of B(j,0) are opposite by the head calculation.
    print(
        "Five positive projected roots. Only 0.1333 < j < 0.1334 remains. A(j,0) > 0 there."
    )


def leading_ratios(F, data):
    expected0 = [
        [
            (1, Q(-3, 8)),
            (0, Q(-3, 16)),
            (1, Q(1, 2)),
            (0, Q(1, 16)),
            (1, Q(3, 2)),
            (0, -1),
            (),
        ],
        [
            (1, Q(3, 16)),
            (2, Q(-15, 2)),
            (1, Q(-1, 4)),
            (2, Q(1, 2)),
            (1, Q(-1, 2)),
            (2, -20),
            (1, -3),
        ],
        [(1, 3), (0, Q(3, 2)), (1, -4), (0, Q(-1, 2)), (1, -12), (0, 8), ()],
    ]
    expected1 = [
        [
            (-3, Q(45, 2)),
            (-4, -9),
            (-3, -18),
            (-2, Q(21, 4)),
            (-1, Q(9, 2)),
            (-2, 9),
            (),
        ],
        [(-3, -12), (-4, 4), (-3, 10), (-2, -2), (-1, -2), (-2, -4), (-1, -2)],
        [(-1, 3), (-2, -2), (-1, -4), (0, Q(1, 2)), (1, 1), (0, 2), ()],
    ]
    expected2 = [
        [
            (-3, Q(-9, 2)),
            (-2, Q(-51, 4)),
            (-3, Q(9, 2)),
            (-2, Q(3, 4)),
            (1, -9),
            (),
            (-1, Q(-9, 2)),
        ],
        [(-1, -3), (0, Q(-7, 2)), (-1, 1), (0, Q(-1, 2)), (3, -8), (), (1, -1)],
    ]
    for inv, expected in enumerate([expected0, expected1]):
        w = na.branch(F, j, g, inv)

        def lead(x, w=w, inv=inv):
            return na.leading(x, j, g, w, inv)

        def check(num, den, want):
            head = lead(den)
            assert head[1]
            got = [na.ratio(lead(z), head) for z in num]
            assert got == want, (got, want)

        for (num, den), want in zip(data, expected, strict=True):
            check(num, den, want)
        if inv:
            # Eliminate the y column on B=0 before testing the four middle roots.
            b = data[1][0]
            for (num, den), want in zip([data[0], data[2]], expected2, strict=True):
                check(
                    [
                        sp.expand(b[5] * a - num[5] * c)
                        for a, c in zip(num, b, strict=True)
                    ],
                    sp.expand(den * b[5]),
                    want,
                )
    print("42 endpoint entries and 14 entries after eliminating y verified")


def check_signs():
    b, c, w, x, y, z, D, r, t = sp.symbols("b c w x y z D r t", nonzero=True)
    a = 3 * b / sp.S(16) - w * t / 16 + y * t**2
    h = 3 / sp.S(16) - c * t / 4 - x * t**2 / 2 - 3 * z * t**3
    assert sp.resultant(h, a * (1 - 8 * D * t**2), t) != 0
    assert sp.discriminant(h, t) != 0
    assert sp.cancel((sp.Rational(45, 2) - 9 * b * t).subs(t, 3 / b)) == -sp.Rational(
        9, 2
    )
    mid = sp.Rational(9, 2) * (c * r**2 - z * r**6) + D * r**4 * (c * r**2 - z * r**6)
    assert (
        sp.cancel(
            mid.subs(b, y * r**4)
            - (sp.Rational(9, 2) + D * r**4) * (c - z * r**4) * r**2
        )
        == 0
    )
    # With t ~ -2yj/z the product of sign(t), sign(B_t) and sign(A)
    # is sign(D) times the sign of 8*y^2*t^14 (after positive rescaling).
    end = -4 * y * t**5 - 2 * z * t**6
    assert (
        sp.cancel(
            (t * end.diff(t) * 2 * D * y * t**9).subs(z, -2 * y / t)
            - 8 * D * y**2 * t**14
        )
        == 0
    )
    print("For D nonzero, signed sums 0 and -1+sign(D). Required jump +2.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    F, L = rows()
    pivot, data = minors(L)
    pivot_nonzero(F, pivot)
    check_crossing(F, data)
    leading_ratios(F, data)
    check_signs()
