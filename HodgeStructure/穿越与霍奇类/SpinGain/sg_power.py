"""Shared exact polynomial readout of SpinGain 87 and 89."""
from sg_exterior import (
    D, EPS, F, P, ax, coeff, inner, low, lower, merge, mul, prime16, reflection,
    scale, shift, sumof,
)


def signed_square(rows):
    return sumof(*(scale(e, mul(m, m)) for m, e in zip(rows, EPS)))


def read(b, z, columns, m2):
    """m2 denotes m^2. Outputs A, C, H including all powers of t."""
    assert reflection(b) == b and reflection(z) == z
    for mi, e in zip(columns, EPS):
        assert reflection(mi) == scale(e, mi)
    a = inner(b, b)
    c = sumof(scale(2, inner(b, z)), *(scale(m2/2, inner(mi, mi)) for mi in columns))
    h = scale(F(1, 8), sumof(inner(lower(P[0], columns[0]), b),
                             inner(lower(P[0], b), columns[0])))
    assert coeff(low(b, b), D) == prime16(a)
    terms = [(1, low(b, z)), (1, low(z, b))]
    terms.extend((m2/2, low(mi, mi)) for mi in columns)
    assert coeff(merge(*terms), D) == prime16(c)
    for mi, pj, e in zip(columns, P, EPS):
        assert not inner(mi, b)
        combined = merge((1, low(mi, b)), (e, low(b, mi)))
        assert coeff(combined, ax(pj, e, shift(pj, 16))) == h
    return a, c, h


def witness(b, z, columns, m2, tau_upper, offset, x):
    """x = t^2. The decision uses rational numbers only."""
    a, c, h = read(b, z, columns, m2)

    def ev(p):
        assert all(j % 2 == 0 for j in p)
        return sum(v*x**(j//2) for j, v in p.items())

    def der(p):
        return sum(v*(j//2)*x**(j//2 - 1) for j, v in p.items() if j)

    A, C, H = ev(a), ev(c), ev(h)
    d_over_t = (der(c) - der(a)*C/A)/A/8
    nu = F(3, 2) + 4*offset**2
    upper = tau_upper - 1 - C/A + nu
    assert min(A, H, -d_over_t, upper) > 0
    ratio2 = 4*nu*x*d_over_t**2/(m2*(H/A)**2*upper**2)
    assert isinstance(ratio2, F)
    return ratio2
