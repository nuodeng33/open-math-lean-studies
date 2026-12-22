"""Independent check of the two conic windows by direct polynomial eliminations.

The two quotient steps use SymPy's univariate division. No calls to
quartic_windows32 or stored polynomials or numerical root approximations.
"""

import sympy as sp

if not __debug__:
    raise RuntimeError("enable assertions")
t, d, e, b, c, q, r, p, m, w, h, j, k = sp.symbols("t d e b c q r p m w h j k")
y2, y3, y4, y5, y6 = sp.symbols("y2 y3 y4 y5 y6")

U = t**8 + y6 * t**6 + y5 * t**5 + y4 * t**4 + y3 * t**3 + y2 * t**2

D = t**2 + d * t + e
P = t**3 + (q - d / 2) * t**2 + b * t + c


def div(P, Q):
    K = sp.Poly(P, t, domain="EX")
    F = sp.Poly(Q, t, domain="EX")
    return K.div(F)[0].as_expr()


# P=M+N. Divide by P and then by D instead of solving for M,N.
Q = div(U, P)
W = div(Q, D)
V = (Q - D * W).expand()
beta = (U - P * Q).expand().coeff(t, 2)
E = (
    P * (W + (t + r - 2 * q) * D)
    + (t + r) * Q
    + beta
    - 3 * t**6
    - p * t**5
    - m * t**4
    - w * t**3
    - h * t**2
    - j * t
    - k
).expand()


def co(p):
    return [p.coeff(t, j) for j in range(6)]


def sub(v, **kw):
    return sp.expand(v.xreplace({globals()[k]: w for k, w in kw.items()}))


def red(x):
    return (
        sp.Poly(x, q, domain="EX")
        .rem(sp.Poly(q**2 - q2, q, domain="EX"))
        .as_expr()
        .expand()
    )


r0 = sp.solve(E.coeff(t, 5), r)[0]
Ej = co(sub(E, r=r0))
q2 = sp.factor(q * q + Ej[4])
Ej = list(map(red, Ej))
L = 3 * d + p
e0 = sp.solve(Ej[3], e)[0]


def kill(x):
    return red(sp.cancel(x.subs(e, e0)))


E0, E1, E2 = [kill(y) for y in Ej[:3]]
cc = (sp.expand(E2 + 2 * q * c) - sub(E2, c=0, b=0)).expand()
assert red(cc - 2 * q * (q + p / 2) * b) == 0
H = E2.subs({b: 0, c: 0})
cn0 = (q + p / 2) * b + H / (2 * q)
B1 = red(sp.cancel(E1.subs(c, cn0)))
B0 = red(sp.cancel(q * E0.subs(c, cn0)))


# C. Recover the pure rows in descending order.
a, bt, r2, f, g, n, v, v0, l = sp.symbols("a bt r2 f g n v v0 l")
M = t**3 - d * t**2 / 2 + f * t + g
N = q * t**2 + n * t
V1 = v * t + v0
Y0 = D * (M**2 - N**2 + a * D + V1) + bt * M
nj = (
    M**2
    - N**2
    + 2 * a * D
    + V1
    - 2 * q * D * N
    + (t + l) * (2 * D * M + bt)
    - 3 * t**6
    - p * t**5
    - m * t**4
    - w * t**3
    - h * t**2
    - j * t
    - k
).expand()
sol = {}
for var, idx in [(f, 6), (g, 5), (a, 4), (v, 3), (v0, 2)]:
    num = (Y0 - U).expand().coeff(t, idx).xreplace(sol).expand()
    sol[var] = sp.expand(-num.subs(var, 0) / num.coeff(var))
js = co(nj.xreplace(sol).expand())
sol[l] = sp.cancel(-js[5].subs(l, 0) / js[5].coeff(l))
a0, a1, a2, a3, a4, a5 = [red(g.xreplace(sol)) for g in js]
assert a5 == a4 == 0
assert sp.cancel(a3.subs(e, e0)) == 0
r1 = red((a1 - d * a2).expand())
rc = red((a0 - e * a2).expand())
beta2 = sp.cancel(-rc.subs(bt, 0) / rc.coeff(bt))
rn = red(sp.cancel((a2.subs(bt, beta2)).subs(e, e0) * L**2))
cf = sp.factor(sp.cancel(-4 * L * r1.subs(e, e0)))
cdis = sp.factor(red(sp.discriminant(rn, n)))
disc = red(B1.coeff(b, 1) ** 2 - 4 * B1.coeff(b, 2) * B1.coeff(b, 0))


# Center the remaining quadratic and cubic on the two sheets.
U1 = B1.coeff(b, 1)
V1 = red(B0.coeff(b, 2))
V2 = B0.coeff(b, 1)
V3 = B0.coeff(b, 0)
slope = red(-q * (3 * U1**2 + disc) - 2 * L * V1 * U1 + L**2 * V2)
inter = red(
    q * (U1**3 + 3 * disc * U1) + L * V1 * (U1**2 + disc) - L**2 * V2 * U1 + L**3 * V3
)

S = sp.cancel(-slope.coeff(q, 0) / L**3)
K = sp.cancel(inter.coeff(q, 1) / L**3 + k)
assert (
    not K.has(k)
    and not inter.coeff(q, 0)
    and sp.expand(slope.coeff(q, 1) + cf / 2) == 0
)
assert sp.expand(q2 - L**2 / 12 + m + p**2 / 12 - 2 * y6) == 0
assert sp.cancel(cdis - 4 * L**2 * (disc - cf / 2)) == 0
assert not any(expr.has(q, k) for expr in (S, K, disc, cf))
assert sp.cancel((H + 2 * S).subs({q: 0, m: L**2 / 12 - p**2 / 12 + 2 * y6})) == 0
print("Two direct coefficient maps give the common conic and discriminant test")


def one_curve(M, H2):
    fixed = {v: 0 for v in (p, w, j, y2, y3, y4, y5, y6)}
    fixed.update({m: M, h: H2})
    # Recompute the elimination directly before centering.
    low = sp.resultant(B1.subs(fixed), B0.subs(fixed), b)
    raw = sp.factor(sp.resultant(q * q - q2.subs(fixed), low, q))
    assert sp.degree(raw, d) == 34
    u0, v0, t0, r0 = (v.subs(fixed).cancel() for v in (disc, S, K, cf))
    assert (
        sp.cancel(
            raw
            - (3 * d / 2) ** 6
            * (
                (
                    q2.subs(fixed) * (t0 - k) ** 2
                    - u0 * (v0**2 + q2.subs(fixed) * r0**2 / (4 * (3 * d) ** 6))
                )
                ** 2
                - q2.subs(fixed) * (u0 * v0 * r0 / (3 * d) ** 3) ** 2
            )
        )
        == 0
    )
    return raw, r0


def iseven(f, x, t):
    pol = sp.Poly(f, x)
    assert all(i % 2 == 0 for (i,), _ in pol.terms())
    return sp.Poly(sum(c * t ** (i // 2) for (i,), c in pol.terms()), t)


x = sp.Symbol("x")
raw, ph = one_curve(1, 0)
assert iseven(ph, d, x).count_roots(sp.Rational(4, 3), sp.oo) == 0
r = iseven(raw, d, x)
assert r.degree() == 17
# This discriminant is computed in k without using the endpoint parametrization.
assert sp.monic(sp.gcd(r.as_expr(), r.diff().as_expr()), x) == x**2
di = sp.factor_list(sp.discriminant(r.exquo(sp.Poly(x**3, x)).as_expr(), x), k)[1]
print(
    "Degrees and multiplicities of the projected discriminant",
    [(sp.degree(pol, k), power) for pol, power in di],
)
[crit] = [sp.Poly(pol, k) for pol, power in di if sp.degree(pol, k) == 17]
lo = sp.Rational(757312606859426, 10**16)
hi = sp.Rational(757312606859427, 10**16)
assert crit.count_roots(lo, hi) == 1
for label, hit in [
    (-1, True),
    (0, True),
    (sp.Rational(1, 32), False),
    (lo, False),
    (hi, True),
    (1, True),
]:
    assert (
        bool(
            sp.Poly(r.as_expr().subs(k, label), x).count_roots(sp.Rational(4, 3), sp.oo)
        )
        == hit
    )
assert sp.factor(r.as_expr().subs(k, 0)).as_powers_dict()[x - 2] == 4
print("Degree-17 threshold, contact multiplicity four and k=1/32 confirmed")
raw, ph = one_curve(0, 3)


def strip(expr):
    r = iseven(expr, d, x)
    while not r.eval(0):
        r = r.exquo(sp.Poly(x, x))
    return r


assert strip(ph).count_roots(0, sp.oo) == 0
for label, hit in [(-3, True), (sp.Rational(5, 2), False), (3, False), (4, True)]:
    assert bool(strip(raw.subs(k, label)).count_roots(0, sp.oo)) == hit
# Directly retain e,n in the split vertex equations.
fixed = {p: 0, w: 0, j: 0, m: 0, h: 3, d: 0, q: 0, y2: 0, y3: 0, y4: 0, y5: 0, y6: 0}
assert not a1.subs(fixed) and not a3.subs(fixed)
assert sp.expand(a2.subs(fixed) - n**2 - 3 * e**2 / 4 + 3) == 0
assert sp.expand(rc.subs(fixed) + k - 3 * e + e**3) == 0
assert H.subs(fixed) != 0
print("Split conic, nonsingular exterior samples and entire vertex checked")
