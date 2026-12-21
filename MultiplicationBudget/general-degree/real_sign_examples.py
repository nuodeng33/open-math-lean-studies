"""Small exact computations for REAL-SIGN-TEST.md, not the large MF-25 cases."""

from functools import lru_cache
from itertools import pairwise, product

import sympy as sp
from sympy.polys.matrices import DomainMatrix

if not __debug__:
    raise RuntimeError("enable assertions")

t, y, u, v = sp.symbols("t y u v")


def add(a, b):
    return tuple(x + y for x, y in zip(a, b, strict=True))


def tables(f, variables):
    """Trace forms for the separated-power gradient quotient."""
    rules = []
    n = len(variables)
    for i, x in enumerate(variables):
        eq = sp.Poly(sp.diff(f, x), *variables)
        d = eq.total_degree()
        lead = tuple(d * int(i == j) for j in range(n))
        c = eq.coeff_monomial(lead)
        assert c != 0
        rule = [(p, sp.cancel(-coeff / c)) for p, coeff in eq.terms() if p != lead]
        assert all(sum(p) < d for p, b in rule)
        rules.append((d, rule))
    dims = tuple(d for d, _ in rules)
    basis = list(product(*(range(d) for d in dims)))

    @lru_cache(None)
    def nf(power):
        for i, degree in enumerate(dims):
            if power[i] < degree:
                continue
            result = {}
            left = tuple(v - degree * int(j == i) for j, v in enumerate(power))
            for beta, b in rules[i][1]:
                for gamma, c in nf(add(left, beta)).items():
                    result[gamma] = result.get(gamma, 0) + b * c
            return {p: sp.expand(c) for p, c in result.items() if c != 0}
        return {power: sp.S.One}

    @lru_cache(None)
    def trace(power):
        return sp.expand(sum(nf(add(power, a)).get(a, 0) for a in basis))

    def form(h):
        terms = sp.Poly(h, *variables).terms()

        @lru_cache(None)
        def entry(power):
            return sp.expand(sum(c * trace(add(power, alpha)) for alpha, c in terms))

        return sp.Matrix([[entry(add(a, b)) for a in basis] for b in basis])

    return form, len(basis)


def clear_common(h):
    # Only positive powers of t are needed to remove the Laurent denominators.
    low = min(
        (
            int(term.as_powers_dict().get(t, 0))
            for a in h
            for term in sp.Add.make_args(sp.expand(a))
        ),
        default=0,
    )
    return (h * t ** max(0, -low)).applyfunc(sp.expand)


def signs(h):
    h = clear_common(h)
    A = DomainMatrix.from_Matrix(h)
    return [sp.Poly(A.domain.to_sympy(a), t) for a in A.charpoly()]


def lead(c, point=None):
    for (_index,), a in reversed(c.terms()):
        z = a if point is None else a.subs(y, point)
        if z != 0:
            return z
    return sp.S.Zero


def signature(poly, point=None):
    s = [int(sp.sign(lead(c, point))) for c in poly]

    def changes(seq):
        seq = [v for v in seq if v]
        return sum(a != b for a, b in pairwise(seq))

    return changes(s) - changes([(-1) ** i * v for i, v in enumerate(s)])


def critical(residual, variables, D):
    size = (2 * D - 1) ** len(variables)
    f = residual + t ** (size + 1) * sum(x ** (2 * D) for x in variables)
    H, B = tables(f, variables)
    assert B == size
    return signs(H(1)), signs(H(t**B - f))


def oracle(forms, point=None):
    a, b = [signature(form, point) for form in forms]
    assert (a + b) % 2 == 0 and a >= abs(b)
    return (a + b) // 2


def one_parameter(d):
    forms = critical((u**d - y) ** 2, (u,), d + 1)
    target_tests = []
    for form in forms:
        for c in form:
            lc = lead(c)
            if lc == 0:
                continue
            for p, e in sp.factor_list(lc, y)[1]:
                target_tests.append(sp.cancel(p / sp.LC(p, y)))
    factors = sorted(set(target_tests), key=str)
    walls = []
    for p in factors:
        if sp.degree(p, y) == 1:
            walls.append(p)
        else:
            assert sp.degree(p, y) == 2 and sp.discriminant(p, y) < 0
    assert walls == ([y, y + 1] if d == 2 else [y])
    tests = (-2, -1, sp.Rational(-1, 2), 0, 1)
    counts = [oracle(forms, x) for x in tests]
    assert counts == ([0, 0, 0, 1, 2] if d == 2 else [1, 1, 1, 1, 1])
    print(
        f"u^{d} = y",
        "real walls",
        walls,
        "counts at -2,-1,-1/2,0,1",
        counts,
        flush=True,
    )
    outer(walls)


def outer(walls):
    # A full sign table for one or two walls. Multiply by G^2 so that
    # the critical points on the walls do not enter any sum.
    g = sp.prod(walls)
    H, B = tables(g**2 - t * y ** (2 * len(walls) + 2), (y,))
    assert B == 2 * len(walls) + 1
    patterns = list(product((-1, 1), repeat=len(walls)))
    values = []
    for mask in product((0, 1), repeat=len(walls)):
        h = g**2 * sp.prod(p**e for p, e in zip(walls, mask, strict=True))
        m = signature(signs(H(h)))
        values.append((m, mask))

    def count(sigma):
        raw = sum(
            m * sp.prod(s**j for s, j in zip(sigma, mask, strict=True))
            for m, mask in values
        )
        assert raw % len(patterns) == 0
        return raw // len(patterns)

    counts = {p: count(p) for p in patterns}
    assert all(c >= 0 for c in counts.values())
    realized = [p for p in patterns if counts[p] > 0]
    assert realized == (
        [(-1, -1), (-1, 1), (1, 1)] if len(walls) == 2 else [(-1,), (1,)]
    )
    print("outer signs and counts", counts, flush=True)


def escaping():
    forms = critical(u**2 + (u * v - 1) ** 2, (u, v), 3)
    assert oracle(forms) == 0
    print(
        "unattained zero infimum: 25-dimensional critical algebra, admissible count 0"
    )


if __name__ == "__main__":
    one_parameter(2)
    one_parameter(3)
    escaping()
