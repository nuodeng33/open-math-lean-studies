"""Seven-coordinate inverse on a principal open subset of the product20 chart.

Coefficients are in ascending degree. Inputs must be monic and centered.
The three nonzero guards are hypotheses of this inverse, not necessary
conditions for membership in the original six-product chart.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "algebra"))
from square_inverse import check_prefix, prefix_guard

LOW = (0, 1, 2, 4)
FREE = ("c6", "c5", "c4", "c2", "c1", "d8", "d4")
FINAL = (19, 10, 9, 7, 6, 5, 3)


class GuardZero(ValueError):
    """The named linear solve is singular at these parameter values."""


def require_nonzero(value, name):
    if not value:
        raise GuardZero(name)


# Keep these operations generic over Q and Q[parameters] for the symbolic checks.
def vector(degree, entries):
    return [entries.get(i, 0) for i in range(degree+1)]


def add(x, y):
    out = [0] * max(len(x), len(y))
    for terms in (x, y):
        for i, a in enumerate(terms):
            out[i] += a
    return out


def scale(a, x):
    return [a*b for b in x]


def sub(x, y):
    return add(x, scale(-1, y))


def mul(x, y):
    out = [0] * (len(x)+len(y)-1)
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            out[i+j] += a*b
    return out


def monomial(i):
    return vector(i, {i: 1})


def bases(c, d):
    w = [monomial(i) for i in LOW] + [c]
    # 1*C is already in W. The remaining four C-products have new degrees.
    linear = w + [mul(c, t) for t in w[1:]]
    return w + [mul(d, t) for t in linear], linear


def divide_pivots(source, basis):
    """Unique coefficient reduction by monic polynomials of distinct degrees."""
    remainder = list(source)
    pivots = [0] * len(basis)
    for j in sorted(range(len(basis)), key=lambda j: len(basis[j]), reverse=True):
        f = basis[j]
        assert f[-1] == 1
        if len(f) <= len(remainder):
            pivots[j] = remainder[len(f) - 1]
            for i, a in enumerate(f):
                remainder[i] -= pivots[j] * a
    return remainder, pivots


def reduction(p, c, d):
    return divide_pivots(sub(p, mul(c, mul(d, d))), bases(c, d)[0])


def forward(c, d, pivots):
    basis, _ = bases(c, d)
    assert len(pivots) == len(basis)
    p = mul(c, mul(d, d))
    for a, f in zip(pivots, basis):
        p = add(p, scale(a, f))
    return p


@dataclass
class Recovery:
    c: list
    d: list
    pivots: list
    guards: tuple
    residuals: tuple

    def output(self):
        return forward(self.c, self.d, self.pivots)


def upper(p, c6, c5, c4, c2, c1, d8, d4):
    c = vector(8, {8: 1, 6: c6, 5: c5, 4: c4, 2: c2, 1: c1})
    d10, d9 = (p[30] - c6) / 2, (p[29] - c5) / 2
    c[3] = (p[27] - 4*(c6*d9+c5*d10) + 4*c6*c5 - 2*d10*d9) / 3
    d7 = c[3] + c6*d9 + c5*d10 - 2*c6*c5
    d = vector(12, {12: 1, 10: d10, 9: d9, 8: d8, 7: d7, 4: d4})
    for idx, degree in ((6, 26), (5, 25), (3, 23)):
        d[idx] = reduction(p, c, d)[0][degree] / 2

    return c, d


def recover(target, free):
    """Return the candidate and the seven residuals, or raise GuardZero.

    On this stratum all seven vanish iff this free vector lifts to the chart.
    The exact direct reconstruction below also applies to off-image targets.
    """
    p = list(map(Q, target))
    if len(p) != 33 or p[-2:] != [0, 1]:
        raise ValueError("expected 33 coefficients with p31=0 and p32=1")
    c6, c5, c4, c2, c1, d8, d4 = map(Q, free)
    c, d = upper(p, c6, c5, c4, c2, c1, d8, d4)
    d10, d9 = d[10], d[9]
    r, pivots = reduction(p, c, d)
    a = pivots[-1]  # coefficient of D*C², with pivot at degree 28
    e, _ = divide_pivots(d, bases(c, d)[1])
    assert all(not v for i, v in enumerate(e) if i not in (6, 5, 3))
    t6, t5, t3 = e[6], e[5], e[3]
    lam = t3 + (d10-2*c6)*t5 + (d9-2*c5)*t6
    delta = prefix_guard(c, d)
    for value, name in ((a, "a"), (lam, "lambda"), (delta, "delta")):
        require_nonzero(value, name)
    c[0] = (r[15] - 2*c5*r[18] - 2*c6*r[17]) / lam
    d[2] = (r[18] - t6*c[0]) / a
    d[1] = (r[17] - t5*c[0]) / a
    d[0] = reduction(p, c, d)[0][11] / (a*delta)

    r, pivots = reduction(p, c, d)
    assert all(not v for i, v in enumerate(r) if i not in FINAL)
    assert sub(p, forward(c, d, pivots)) == r
    check_prefix(c, d)
    return Recovery(c, d, pivots, (a, lam, delta), tuple(r[i] for i in FINAL))


def recover_six(target, free):
    """Solve the degree-19 residual first on the further open subset t6 != 0."""
    p = list(map(Q, target))
    if len(p) != 33 or p[-2:] != [0, 1]:
        raise ValueError("expected 33 coefficients with p31=0 and p32=1")
    c6, c5, c4, c2, d8, d4 = map(Q, free)
    c, d = upper(p, c6, c5, c4, c2, 0, d8, d4)
    e, _ = divide_pivots(d, bases(c, d)[1])
    require_nonzero(e[6], "t6")
    c1 = reduction(p, c, d)[0][19] / e[6]
    z = recover(p, [c6, c5, c4, c2, c1, d8, d4])
    assert z.residuals[0] == 0
    return z