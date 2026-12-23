"""Check the lower-slot bounds by monomial divisibility, with tau = rho * T."""

import sympy as sp

from double_four44 import A, B, C, mu, prod

# All capital and lower-case scale symbols are bounded. The implicit
# coefficient symbols can vary independently from one block to another.
rho, T, X, Y, m, n, D, S, lbar, nu = sp.symbols("rho T X Y m n D S lbar nu")
L = sp.Symbol("lambda") / rho
tau = T * rho
eps = tau * sp.Symbol("eps_sign")
Y4 = Y + tau**4
markers = (rho, T, X, Y, m, n, D, S, lbar)


def block(i):
    sign = (-1) ** i

    def u(k):
        return sp.Symbol(f"w{i}_{k}")

    return {
        24: i * tau**2 * u(24),
        22: tau**3 * u(22),
        21: tau**3 * Y4 * u(21),
        20: eps * sign + tau**2 * u(20),
        19: tau**4 * Y4 * u(19),
        18: tau**2 * u(18),
        17: tau**2 * Y4 * u(17),
        16: 1 + tau * u(16),
        15: tau**3 * Y4 * u(15),
        14: tau * u(14),
        13: tau * Y4 * u(13),
        12: u(12),
        11: tau * Y4 * u(11),
        10: X * u(10) + tau * u(30),
        9: Y * u(9) + tau * Y4 * u(29),
        8: u(8),
        7: tau * Y4 * u(7),
        6: n * u(6),
        5: m * u(5),
        4: u(4),
        3: D * u(3),
        2: sign * L + lbar * u(2),
        1: S * u(1),
        0: u(0),
    }


def check_bound(expr, bound):
    def monomials(p):
        for term in sp.Add.make_args(sp.expand(p)):
            if term == 0:
                continue
            ex = term.as_powers_dict()
            yield tuple(ex.get(a, 0) for a in markers)

    divisors = list(monomials(bound))
    for term in monomials(expr):
        assert any(
            all(i >= j for i, j in zip(term, b, strict=True)) for b in divisors
        ), (term, bound)


def check():
    F, G = block(0), block(1)
    y = prod(F, G)

    def slot(k):
        return sp.expand(y[k].xreplace({B: 0, C: 0, mu: eps * nu}))

    check_bound(slot(21) - F[5] - G[5], Y4 + tau * m + tau * S + tau**3 * D)
    check_bound(slot(22) - F[6] - G[6], X + tau / rho)
    check_bound(slot(17) - F[1] - G[1], Y4 + m + tau * S + D)
    check_bound(slot(3) - L * (G[1] - F[1]), S + D / rho)
    check_bound(
        slot(11) - L * (G[9] - F[9]), tau * Y4 / rho + D + Y4 + (X + tau) * S + m * n
    )
    check_bound(
        slot(9) - F[8] * G[1] - G[8] * F[1], Y4 + m + tau * D + tau**2 * Y4 / rho
    )
    check_bound(slot(18) - F[2] - G[2], X + n + D + Y4 + m + tau / rho)
    check_bound(
        slot(10) - L * (G[8] - F[8] + A * (G[10] - F[10])),
        lbar + X + n + D + Y4 + m + tau / rho,
    )
    check_bound(
        slot(7) - L * (G[5] - F[5]) - F[6] * G[1] - G[6] * F[1], m + D + tau * Y4 / rho
    )
    # Verify the first non-negligible terms after the rates of Section 3.
    values = {
        X: tau,
        Y: tau * rho**2,
        D: tau * rho**2,
        m: tau * rho,
        n: tau / rho,
        S: rho,
    }
    low21 = slot(21) - F[5] - G[5] - eps * (G[1] - F[1])
    low22 = slot(22) - F[6] - G[6] + 2 * eps * L
    check_bound(low21.xreplace(values), tau * rho**2)
    check_bound(low22.xreplace(values), tau)
    print(
        "Nine slot bounds and the two leading sums checked by exact monomial comparison"
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    check()
