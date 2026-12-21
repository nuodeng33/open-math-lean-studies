"""Exact checks for TERMINAL-55.md, using only the two residual shape rows."""

if not __debug__:
    raise RuntimeError("enable assertions")

import sympy as s

u, ell, k, r = s.symbols("u ell k r")
one = s.S.One
m = u**4 + u**2 / 2 + ell * u + k + ell**2 / 2 - one / 8
j = u**3 + ell * u**2 + k * u + ell * (one / 2 - k)
v = 8 * k**2 + 4 * k - 1
beta = -ell * (v + 4 * ell**2) / 4
om = k**2 - k - 2 * k * ell**2 - ell**2 / 2 + one / 8
assert s.expand(m**2 - j**2 - u**8 + om * u**2 + beta * u).has(u) is False
jac = s.Matrix([beta, om]).jacobian((ell, k))
assert (
    s.expand(
        4 * jac.det()
        + 16 * k**3
        + 48 * k**2 * ell**2
        + 48 * k * ell**2
        - 6 * k
        - 24 * ell**4
        - 6 * ell**2
        + 1
    )
    == 0
)

for sign in [-1, 1]:
    for a, b in [(0, (2 + sign * s.sqrt(2)) / 4), (sign * one / 2, 0)]:
        sub = {ell: a, k: b}
        assert s.simplify(beta.subs(sub)) == s.simplify(om.subs(sub)) == 0
        assert s.simplify(jac.det().subs(sub)).is_zero is False


def solve(rhs, sub):
    """Keep j'_2, j'_1 for the final two-by-two shape solve."""
    m0, j0 = [f.subs(sub) for f in [m, j]]
    a, b = ell.subs(sub), k.subs(sub)
    t = s.Poly(rhs.subs(sub), u)
    M2 = t.nth(6) / 2
    M1 = t.nth(5) / 2
    M0 = t.nth(4) / 2 - M2 / 2
    J0 = M1 / 2 + a * M2 - t.nth(3) / 2
    M = M0 + M1 * u + M2 * u**2
    J = J0
    rem = s.Poly(2 * (m0 * M - j0 * J) - t.as_expr(), u)
    assert rem.degree() <= 2
    sol = jac.subs(sub).inv() * s.Matrix([rem.nth(1), rem.nth(2)])
    alpha, mu = map(s.factor, sol)
    M += alpha * (u + a) + mu
    J += alpha * (u**2 + one / 2 - b) + mu * (u - a)
    w = t.nth(0) - 2 * (m0 * M - j0 * J).subs(u, 0)
    return M, J, s.factor(w), alpha


def contacts(sub):
    M, J, w, c = solve(4 * u**6 - om, sub)
    gam = s.factor(w - beta.subs(sub) * c)

    def row(rhs):
        _, _, wi, si = solve(rhs, sub)
        bi = s.factor((wi - beta.subs(sub) * si) / gam)
        ai = s.factor(si - c * bi)
        return ai, bi

    ab, bb = row(4 * u**5)
    ad, bd = row(-u * (M**2 - J**2))
    return gam, ab, ad, bb, bd


gam, ab, ad, bb, bd = contacts({ell: 0})
assert s.cancel(gam + k * v / (4 * (2 * k - 1))) == 0
assert s.cancel(ab + 2 * (4 * k - 1) / v) == 0
assert s.cancel(ad - (32 * k**3 - 56 * k**2 + 23 * k - 3) / ((2 * k - 1) ** 2 * v)) == 0
assert bb == bd == 0
wr = ab * s.diff(ad, k) - ad * s.diff(ab, k)
assert (
    s.cancel(wr + 2 * (128 * k**3 - 48 * k**2 + 6 * k - 1) / ((2 * k - 1) ** 3 * v**2))
    == 0
)
phi = ab * r + ad

cases = [
    (-1, 10 * r / 3 - 38 * one / 9, -136 * r + 1441 * one / 12, (288 * r - 377) / 27),
    (-one / 4, -8 * r / 3 + 34 * one / 9, -56 * r + 68, 8 * (18 * r - 23) / 27),
]
for b, val, dpsi, dphi in cases:
    assert s.cancel(phi.subs(k, b) - val) == 0
    assert s.cancel(s.diff(phi, k).subs(k, b) - dphi) == 0
    _, ax, ay, bx, by = contacts({k: b})
    assert s.cancel(s.diff(bx * r + by, ell).subs(ell, 0) - dpsi) == 0
    for term in [ax, ay]:
        assert s.cancel(term.subs(ell, -ell) - term) == 0
    for term in [bx, by]:
        assert s.cancel(term.subs(ell, -ell) + term) == 0

print(
    "TERMINAL-55: four regular shapes, exact contact formulas and derivatives verified."
)
