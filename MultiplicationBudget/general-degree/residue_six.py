"""Exact Laurent identities for RESIDUE-SIX.

Requires the unchanged SymPy reversed-series module residue_five.py.
No numerical root checks and no assumptions about a target are used.
"""

from sympy import cancel, expand, rem, symbols

import residue_five as m

if not __debug__:
    raise RuntimeError("enable assertions")

# Need weight at most 13, C two Laurent rows beyond the first verifier.
for j in (32, 33):
    m.C[j] = m.add(
        m.Z.get(j, {}),
        m.scale(
            m.add(m.coeff(m.C, m.mark, j), m.mul(m.beta, m.coeff(m.C, m.C, j - 4))),
            -1,
        ),
    )
    m.neg[j] = m.C[j]
# The old J already includes 2 beta. Undo its convolution contribution.
for j in (20, 21):
    m.J[j] = m.add(
        m.add(m.mark.get(j, {}), m.scale(m.coeff(m.J, m.C, j), -1)),
        m.scale(m.mul(m.beta, m.C[j - 4]), 2),
    )
    assert m.coeff(m.J, m.C, j) == m.add(
        m.mark.get(j, {}), m.scale(m.mul(m.beta, m.C[j - 4]), 2)
    )


def value(data, n):
    return data.get(n, m.R.zero)


def evaluate(Q, offset, power):
    def row(i, r):
        j = 4 + offset + i
        return value(m.coeff(m.J, Q, j), j - 4 * (power + r))

    def B(f):
        return f(5) + (m.v - m.e) * f(2) + (m.u - m.d) * f(3)

    def C(f):
        return (
            f(9)
            + 2 * m.d * f(7)
            + 2 * m.e * f(6)
            + m.d**2 * f(5)
            + 2 * m.d * m.e * f(4)
            + m.e**2 * f(3)
        )

    def A(f):
        return m.V * f(2) + m.U * f(3)

    def W(f):
        return m.V * (f(6) + m.d * f(4)) + m.U * (f(7) + m.e * f(4))

    return (
        A(lambda j: row(j, -1)),
        B(lambda j: row(j, -1)),
        W(lambda j: row(j, 0)),
        C(lambda j: row(j, 0)),
    )


one = m.top({0: 1})
lk = 2 * m.U * m.V
for q, off, bound, expected in (
    (one, 0, 1, 2 * ((m.h - lk) * m.g + m.V * m.z1 + m.U * m.z2)),
    (m.Sn, 8, 3, 0),
    (m.psi, 4, 3, 0),
    (m.neg, 20, 6, 0),
):
    assert evaluate(q, off, bound)[3] == expected
    assert all(evaluate(q, off, w)[3] == 0 for w in range(bound + 1, 10))
print("Leading L^2 residues verified")

# First jet at the aligned data. The solved x, y, z_0 jets can be omitted.
a1, b1, w1, c1 = tuple(x - y for x, y in zip(evaluate(m.Sn, 8, 2), evaluate(one, 0, 0)))
a0, b0, w0, c0 = evaluate(m.neg, 20, 5)


# s^1 term of gamma at c_*=a=0. Subtract H X^2, H X before old H.
def cv(i):
    return value(m.C[20 - i], 16 - i)


def hv(i):
    return value(m.H.get(8 - i, {}), 8 - i)


def raw(i):
    return cv(i) - m.z1 * hv(i - 2) - m.z2 * hv(i - 1)


def red(i):
    return raw(i) - raw(8) * hv(i)


g1, g2 = red(6), red(5)
g3 = red(3) - m.e * g1 - m.d * g2
e1 = -m.V * (m.p + g1) - m.U * (m.vs[18] + g2) + lk * m.b
e3 = m.h * m.b - g3 + m.i * m.z2 + m.l * m.z1
r1 = lk * (c1 - 2 * b1 + 2 * e3) - (m.h - lk) * w1 - 2 * m.h * (e1 - a1)
r0 = lk * (c0 - 2 * b0) - (m.h - lk) * w0 + 2 * m.h * a0

alpha, d, e, U, V, h = symbols("alpha d e U V h")


def reduced(Q):
    v = lambda x: x.as_expr()
    z = Q.as_expr().subs(
        {
            v(m.r): 0,
            v(m.a): 0,
            v(m.tau): v(m.theta) / 3,
            v(m.m): alpha * U,
            v(m.n): -alpha * V,
            v(m.i): alpha * U / 2,
            v(m.l): -alpha * V / 2,
            v(m.w): h + e * U + d * V + 2 * d * e,
            v(m.u): U + 2 * d,
            v(m.v): V + 2 * e,
        }
    )
    return expand(z)


assert reduced(cv(12)) == reduced(cv(10) - m.z1) == reduced(cv(9) - m.z2) == 0
assert reduced(r0) == 4 * alpha**2 * U**2 * V**2
f1, f2, f4, b, p, q, j, t, E0, E2, E3, theta, delta = symbols(
    "f1 f2 f4 b p q j t E0 E2 E3 theta delta"
)
R = reduced(r1)
Fg = V * (f2 - d * f4) + U * (f1 - e * f4)
expected = h * (Fg + 4 * (V * p + U * q) - (V * E2 + U * E3))
R = expand(R - expected)
assert R.free_symbols.isdisjoint({f1, f2, f4, t, b, p, q, E0, E2, E3})
assert R.diff(delta) == 2 * U * V * h
# On the exceptional head, U=O(1/p), h=O(1/p), whereas the three low H slots
# and theta are O(p) and delta is O(p^3). Test term by term.
weights = {"U": -1, "h": -1, "H1": 1, "H2": 1, "H4": 1, "theta": 1, "delta": 3}
for term in R.as_ordered_terms():
    degree = sum(
        weights.get(str(var), 0) * power for var, power in term.as_powers_dict().items()
    )
    assert degree <= 2
print("First jet, affine f,i-prime dependence and exceptional-head weights verified")

X, B, c, F, x = symbols("X B c F x")
A = rem(X**56, X**12 + B * X**4 + c * X**2 + X + F, X)
a = lambda n: expand(A).coeff(X, n)
assert expand(a(7) + 10 * B * (6 * B * c * F + B + 2 * c**3)) == 0


def mon(z):
    return cancel(z.subs({B: x * c**3, F: -(x + 2) / (6 * x * c)}))


assert cancel(mon(a(3) - B * a(11)) - 5 * c**2 * (18 * c**11 * x**4 + x - 4) / 3) == 0
assert cancel(mon(a(6) - c * a(5)) - c**5 * (15 * x**2 - 20 * x - 28) / 3) == 0
assert cancel(mon(a(11)) + (60 * c**11 * x**5 + x**2 - 4) / (3 * c * x**2)) == 0
print("Residual divisor constraints and both signs verified")
