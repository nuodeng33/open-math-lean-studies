"""Exact polynomial checks for the global two-branch parameter range."""

if not __debug__:
    raise RuntimeError("enable assertions")
import sympy as s

k, t = s.symbols("k t")
r = (
    3
    * (8 * k * k - 8 * k + 1)
    * (32 * k * k - 16 * k + 1)
    / (32 * k * (6 * k - 1) * (2 * k - 1) ** 2)
)
u = -(16 * k * k + 16 * k - 3) / (8 * k * k + 4 * k - 1)
v = (
    (8 * k * k - 8 * k + 1)
    * (32 * k * k - 15 * k + 2)
    / (8 * k * (2 * k - 1) ** 3 * (6 * k - 1))
)
ud = (
    (8 * k * k - 8 * k + 1)
    * (512 * k**4 + 256 * k**3 - 416 * k * k + 112 * k - 1)
    / (32 * k * (2 * k - 1) ** 3 * (8 * k * k + 4 * k - 1))
)
assert s.factor(v - r * u - ud) == 0
m = (
    64
    * k
    * k
    * (1 - 2 * k) ** 2
    * (1 - 6 * k)
    / ((1 - 4 * k - 8 * k * k) * (16 * k * k - 4 * k + 1))
)


def diff(q):
    return s.cancel((q - q.subs(k, t)) / (k - t))


def num(q):
    return s.fraction(s.cancel(q))[0]


def exclude(q, b):
    res = s.Poly(s.resultant(num(diff(r)), num(q), t), k, domain=s.QQ)
    assert not res.is_zero
    before = res.degree()
    for endpoint in [0, b]:
        fac = s.Poly(k - endpoint, k, domain=s.QQ)
        while res.eval(endpoint) == 0:
            res = res.exquo(fac)
    roots = res.count_roots(0, b)
    assert roots == 0
    print(
        "resultant degree",
        before,
        "after endpoint removal",
        res.degree(),
        "open interval count",
        roots,
    )


exclude(diff(v), s.S.One / 8)
exclude(diff(u) + m * diff(v), s.S.One / 6)

lo = s.Rational(11011, 100000)
hi = s.Rational(11012, 100000)
cubic = 192 * k**3 - 296 * k**2 + 112 * k - 9
assert cubic.subs(k, lo) < 0 < cubic.subs(k, hi)
assert (
    s.factor(
        (r - s.S.One / 3) * 96 * k * (2 * k - 1) ** 2 * (6 * k - 1)
        - (8 * k - 1) * cubic
    )
    == 0
)


def poly_sign(q):
    p = s.Poly(q.subs(k, lo + (hi - lo) * k), k)
    c = p.nth(0)
    assert abs(c) > sum(abs(p.nth(j)) for j in range(1, p.degree() + 1))
    return s.sign(c)


def positive(q):
    f, g = s.fraction(s.cancel(q.subs(t, s.S.One / 8)))
    assert poly_sign(f) * poly_sign(g) == 1


lam = -diff(u) / diff(v)
positive(lam - m)
positive(lam - m.subs(k, t))
print("PASS")
