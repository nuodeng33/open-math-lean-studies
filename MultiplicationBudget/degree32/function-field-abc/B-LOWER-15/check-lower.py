"""Negative Y6, arbitrary Y5 and Y3. Python 3, python-flint 0.9.0.

All enclosures use rational arithmetic. This script reconstructs the AS
shape from binomial expansions, independently of check-angular.py.
"""

from flint import fmpq as Q
from flint import fmpq_mpoly_ctx as Context

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

C = Context.get(["w", "d"])
w, d = C.gens()
one = C.constant(1)
zero = C.constant(0)

# In D(w*t) the four nonconstant coefficients are polynomials.
r = w + 5 * d / 2 - Q(35, 24)
cw = (
    5 * w * w / 4
    + 5 * (-77 + 72 * d + 48 * d**2) * w / 192
    + (480 * d**3 - 480 * d**2 - 126 * d + 157) / 288
)
D = [zero, w, w**2 * d, w**3 * r, w**3 * cw]


def series(exponent):
    # Sum binom(exponent, m) * (D(w*t)-1)^m through t^13.
    term = [one] + [zero] * 13
    result = term[:]
    coeff = Q(1)
    for m in range(1, 14):
        coeff *= (exponent + 1 - m) / m
        term = [
            sum((term[k - i] * D[i] for i in range(1, min(k, 4) + 1)), zero)
            for k in range(14)
        ]
        result = [a + coeff * b for a, b in zip(result, term)]
    return result


def strip(p, n):
    q, residue = divmod(p, w**n)
    assert not residue
    return q


fi, gi, hi = [series(Q(k, 2)) for k in (-1, 1, -3)]
assert not fi[7]
f = strip(-2 * gi[13] + 3 * w * gi[12] + w**2 * (3 * d - Q(15, 4)) * gi[11], 10)
g = strip(gi[11], 10)
x = strip(2 * fi[8], 6)
y = strip(2 * (fi[9] + w * fi[8]), 7)
j = strip(
    (hi[5] + 5 * w * hi[4] / 2) * (hi[5] - 3 * w * hi[4] / 2)
    - hi[3] * (hi[7] + w * hi[6] - 15 * w**2 * hi[5] / 4),
    8,
)


# Directly differentiate the two coordinates after multiplying their
# individual logarithmic derivatives by 26. Clear only g*w*f in the
# determinant. The resulting polynomial works at x*y=0 as well.
def row(z, power, weight, var):
    return (
        26 * g * w * f * z.derivative(var)
        + 13 * z * w * f * g.derivative(var)
        + power * z * g * f * w.derivative(var)
        - weight * z * g * w * f.derivative(var)
    )


def det_num():
    a, b = [row(x, 16, 27, t) for t in ("d", "w")]
    c, e = [row(y, 22, 29, t) for t in ("d", "w")]
    z, residue = divmod(a * e - b * c, g * w * f)
    assert not residue
    return z


z2 = det_num()
# In capitalized polynomials the first generator denotes u=w+2d.
F, G, X, Y, J, Z = [p.compose(w - 2 * d, d) for p in (f, g, x, y, j, z2)]
D0, D1 = Q(95, 100), Q(138, 100)
U0, U1 = Q(132, 100), Q(148, 100)
R = Q(9, 10)
S = Q(79, 100)


def bounds(p):
    coeff = p.to_dict()
    m = coeff.pop((0, 0), Q(0))
    radius = sum(abs(c) for c in coeff.values())
    return m - radius, m + radius


def seed():
    # v in [1.3990,1.3998], d in [1.24,1.255],
    # u = v + (d-1.2475)/20. Sign test for Poincare-Miranda.
    dd = Q(12475, 10000) + Q(75, 10000) * d
    uu = Q(13994, 10000) + Q(4, 10000) * w + Q(75, 200000) * d
    assert U0 < bounds(uu)[0] < bounds(uu)[1] < U1
    assert D0 < bounds(dd)[0] < bounds(dd)[1] < D1
    for h in (F, G, -J, Z):
        assert bounds(h.compose(uu, dd))[0] > 0
    xx, yy = [h.compose(uu, dd) for h in (X, Y)]
    for sign in (-1, 1):
        assert bounds(sign * xx.compose(sign * one, d))[0] > 0
        assert bounds(sign * yy.compose(w, sign * one))[0] > 0


def outside_target(xh, yl, gl, gh, fl, fh, l, h):
    # Conditional on f,g > 0. Here l <= -w <= h. We certify
    # a < -R or both a < R and b > S*a.
    if xh < 0 and gl > 0 and (2 * gl) ** 13 * (-xh) ** 26 * l**16 > R**26 * fh**27:
        return True
    if xh > 0 and (fl <= 0 or (2 * gh) ** 13 * xh**26 * h**16 >= R**26 * fl**27):
        return False
    # Remaining test: y^13 * (-w)^3 > (S*x)^13 * f.
    if yl >= 0 and xh < 0:
        return True
    if yl > 0:
        return yl**13 * l**3 > (S * xh) ** 13 * fh
    if yl < 0 and xh < 0 and fl > 0:
        return (-yl) ** 13 * h**3 < (-S * xh) ** 13 * fl
    return False


def check(a, b, c, e, depth=0):
    # u in [a,b], d in [c,e]. A degenerate box denotes an edge.
    args = ((a + b) / 2 + (b - a) * w / 2, (c + e) / 2 + (e - c) * d / 2)

    def val(p):
        return bounds(p.compose(*args))

    l, h = 2 * c - b, 2 * e - a
    assert l > 0
    fl, fh = val(F)
    if fh < 0:
        return depth, 1
    gl, gh = val(G)
    if gh < 0:
        return depth, 1
    zl, zh = val(Z)
    if zh < 0:
        return depth, 1
    if a != b and c != e and val(J)[1] < 0:
        xl, xh = val(X)
        yl, yh = val(Y)
        # At f=0 exclude x=y=0. At f=g=0 force x,y both positive.
        if (
            fl > 0
            or (gl > 0 and (xl > 0 or xh < 0 or yl > 0 or yh < 0))
            or (xl > 0 and yl > 0)
        ) and (zl > 0 or outside_target(xh, yl, gl, gh, fl, fh, l, h)):
            return depth, 1
    assert depth < 14, (a, b, c, e)
    m, t = (a + b) / 2, (c + e) / 2
    us = [(a, m), (m, b)] if a != b else [(a, b)]
    ds = [(c, t), (t, e)] if c != e else [(c, e)]
    sub = [check(i, k, p, q, depth + 1) for i, k in us for p, q in ds]
    return max(s for s, n in sub), sum(n for s, n in sub)


def gate_check():
    # Only degrees >= 23 are needed. Impose Y29=0 by m9=-B/2.
    ring = Context.get(
        [
            "X",
            "A",
            "B",
            "d",
            "chi",
            "r",
            "s",
            "c",
            "q",
            "m10",
            "m8",
            "m6",
            "m5",
            "m4",
            "m3",
            "n4",
        ]
    )
    (t, a, b, dd, chi, rr, s, c, q, m10, m8, m6, m5, m4, m3, n4) = ring.gens()
    divisor = (
        t**8 + a * t**6 + b * t**5 + dd * t**4 + chi * t**3 + rr * t**2 + s * t + c
    )
    m9 = -b / 2
    m7 = chi + a * m9 + b * m10 - 2 * a * b
    m = (
        t**12
        + m10 * t**10
        + m9 * t**9
        + m8 * t**8
        + m7 * t**7
        + m6 * t**6
        + m5 * t**5
        + m4 * t**4
        + m3 * t**3
    )
    n = q * divisor + n4 * t**4
    output = (divisor * (m**2 - n**2)).to_dict()

    def slot(i):
        return ring.from_dict({(0,) + k[1:]: v for k, v in output.items() if k[0] == i})

    k, ell = m10 - a, m9 - b
    h = chi - a * ell - b * k + 2 * k * ell
    assert not slot(29)
    assert slot(27) == 3 * (chi + b * m10 - 2 * a * b)
    assert h - slot(27) / 3 == 5 * b * (a - 2 * k) / 2
    even_top = {"B": 0, "chi": 0}
    assert slot(25).subs(even_top) == 2 * m5 + s
    assert (slot(23) - 2 * m10 * slot(25)).subs(even_top) == 2 * (m3 - k * m5)


if __name__ == "__main__":
    gate_check()
    print("Fourth gate: top odd coefficient identities verified")
    seed()
    print("Origin: signs on all four sides, f,g,-j,Z > 0 in the seed box")
    for dd in (D0, D1):
        print("d =", dd, "(depth, leaves)", check(U0, U1, dd, dd))
    for uu in (U0, U1):
        print("u =", uu, "(depth, leaves)", check(uu, uu, D0, D1))
    print("Rectangle (depth, leaves)", check(U0, U1, D0, D1))
