"""Exact target-conditioned two-gate transitions over QQ.

SymPy 1.14. Only one indeterminate u (a scalar root) besides x is
used after the prefix coordinates have been supplied. A guard failure
raises Exceptional, never a negative certificate.
"""

from dataclasses import dataclass

from sympy import QQ, Poly, oo
from sympy.polys.fields import field
from sympy.polys.rings import ring

F, u = field("u", QQ)
R, x = ring("x", F)
zero = F.zero
one = F.one


class Exceptional(ValueError):
    """Outside the indicated open chart, or malformed input."""


def guard(cond, reason):
    if not cond:
        raise Exceptional(reason)


def at(f, n):
    return f.get((n,), zero)


def pos(f):
    return f - at(f, 0)


def res(f, g):
    return at(f % g, g.degree() - 1) / g.LC


def root(f):
    """Monic Laurent square root through the constant term."""
    d = f.degree() // 2
    guard(f.degree() == 2 * d and f.LC == 1, "not monic of even degree")
    h = x**d
    for j in range(d - 1, -1, -1):
        h += x**j * (at(f - h * h, d + j) / 2)
    return h


def monic_target(coeff):
    """Ascending rational coefficients. Return normalized Y, scale, shift."""
    y = sum((x**i * F(c) for i, c in enumerate(coeff)), R.zero)
    r = y.degree()
    guard(r >= 32 and r % 8 == 0, "target degree")
    c = y.LC
    shift = -at(y, r - 1) / c / r
    return (
        sum(((x + shift) ** i * (at(y, i) / c) for i in range(r + 1)), R.zero),
        c,
        shift,
    )


def univar(poly):
    return Poly(poly.as_expr(), u.as_expr(), domain=QQ)


def variable(f):
    return f.numer.degree() > 0 or f.denom.degree() > 0


@dataclass
class Step:
    chart: str
    equation: object
    residual: dict
    data: dict
    denominators: tuple

    def polynomials(self):
        """Square-free admissible equation and simultaneous residual gcd."""
        guard(self.equation, "zero scalar equation")
        defining = univar(self.equation.numer).sqf_part()
        for a in (*self.denominators, *self.residual.values(), self.equation):
            guard(
                defining.gcd(univar(a.denom)).degree() == 0,
                "pole over the scalar fiber",
            )
        f = defining
        for c in self.residual.values():
            f = f.gcd(univar(c.numer))
        return defining, f

    def head(self):
        """Monic gcd using only the first remaining weighted row."""
        # The equation and this one coefficient use only the high inputs.
        i = max(self.residual)
        pol = univar(self.equation.numer).sqf_part()
        return pol.gcd(univar(self.residual[i].numer))

    def counts(self):
        # Returns counts of distinct real scalar roots before/after
        # all remaining tests, conditional on the supplied prefix data.
        if self.chart == "C" and self.data["K"].as_expr() < 0:
            return 0, 0
        a, b = self.polynomials()

        def count(g):
            if g.degree() <= 0:
                return 0
            if self.chart == "A":
                guard(g.eval(0) != 0, "zero A scale")
                return int(g.count_roots(0, oo))
            return int(g.count_roots(-oo, oo))

        return count(a), count(b)


def reduce_rows(y, cols):
    """Remove the prescribed free columns in decreasing pivot order."""
    weights = []
    for f in cols:
        guard(f, "zero column")
        a = at(y, f.degree()) / f.LC
        y -= a * f
        weights.append(a)
    return y, weights


def positive_gap(d):
    return [d, *range(d - 2, 0, -1)]


def gap(f, d):
    return f.degree() <= d and not at(f, d - 1)


def check_gap(f, d):
    guard(gap(f, d), "polynomial outside gap space")


def parameters(Y, params):
    d = Y.degree() // 8
    guard(
        d >= 4 and Y.degree() == 8 * d and Y.LC == one and not at(Y, 8 * d - 1),
        "need a centered monic target",
    )
    guard(len(params) == 2 * d - 3, "wrong parameter count")
    pars = list(map(F, params))
    guard(all(not variable(c) for c in pars), "use rational prefix data")
    H = x ** (2 * d) + sum(x ** (2 * d - i) * c for i, c in enumerate(pars[: d - 1], 2))
    U = sum(x ** (d - i) * c for i, c in enumerate(pars[d - 1 :], 2))
    return d, H, U


def last_rows(B, H, T, d):
    rem, co = reduce_rows(B, [T, H])
    return (
        rem,
        co,
        [i for i in range(3 * d - 2) if i not in [0, *positive_gap(d), 2 * d]],
    )


def project(f, L, d):
    return at(f, d - 2) - at(L, d - 2) * at(f, d)


def A_step(Y, params):
    d, H0, p = parameters(Y, params)
    S = root(Y)
    L = x**d + p
    e = pos((S // H0) // L)
    check_gap(e, d)
    s = at(S // H0 - L * e, d)

    def pair(omega):
        J = (L + omega) * (e + (s - omega))
        return pos(S // J), J

    H00, J00 = pair(zero)
    H11, J11 = pair(one)
    slope = at(H11 * J11 - H00 * J00, 2 * d - 1)
    guard(slope, "singular A head")
    omega = at(S - H00 * J00, 2 * d - 1) / slope
    H, J = pair(omega)
    G = H * J
    check_gap(S - G, 2 * d)
    h, he = res(H, L), res(H, e)
    guard(h and he and project(e, L, d), "nonregular A prefix")
    T = H * L
    K = u
    mu = (res(Y, G) + K * res(T * T, G)) / he
    guard(mu.numer.const(), "zero constant of mu")
    delta = -mu / (2 * K)
    V = pos((Y - G * G + T * T * K - H * T * mu) // G) / 2
    check_gap(V, 2 * d)
    B = Y - (G + V) ** 2 + T * T * K - H * T * mu + H * H * (mu**2 / (4 * K))
    check_gap(B, 4 * d)
    equation = 4 * K * res(B, T)
    guard(
        equation.denom.degree() <= 0 and equation.numer.degree() <= 3, "bad A eliminant"
    )
    D = B // H
    U0 = pos(D // L)
    check_gap(U0, d)
    guard(omega - delta, "degenerate A line")
    c = project(D - (L + delta) * U0, L, d) / (2 * (omega - delta) * project(e, L, d))
    M = U0 - e * (2 * c)
    raw = Y - (G + V + c) ** 2 + (T + H * delta - M / (2 * K)) ** 2 * K
    rem, co, slots = last_rows(raw, H, T, d)
    # The X^(3d-1) equation is the cubic. Every other high slot
    # is killed identically by the preceding linear divisions.
    guard((rem - x ** (3 * d - 1) * res(B, T)).degree() <= 3 * d - 3, "unremoved A row")
    return Step(
        "A",
        equation,
        {i: at(rem, i) for i in slots},
        {
            "H": H,
            "L": L,
            "e": e,
            "omega": omega,
            "gamma": s - omega,
            "V": V,
            "K": K,
            "delta": delta,
            "M": M,
            "c": c,
            "weights": co,
        },
        (one / K, one / (omega - delta), *co),
    )


def shared(Y, params):
    d, H, p = parameters(Y, params)
    H += p
    L = pos(root(Y) // (H * root(H)))
    check_gap(L, d)
    H += x ** (d - 1) * (at(Y - H**3 * L**2, 7 * d - 1) / 3)
    check_gap(Y - H**3 * L**2, 7 * d)
    T = H * L
    h = res(H, L)
    guard(h, "singular shared prefix")
    a = res(Y, T * T) / (2 * h)
    W = pos(((Y - H * T * T) - H**3 * L * (2 * a)) // (T * T))
    check_gap(W, d)
    R0 = H + W
    F1 = Y - R0 * (T + H * a) ** 2
    K = -res(F1, H * T) / h
    guard(K, "coincident degree-3d leading shifts")
    v0 = pos((F1 + R0 * H * H * K) // (H * T)) / 2
    G1 = Y - R0 * ((T + H * a + v0) ** 2 - H**2 * K)
    sigma = res(W * L**2, H)
    guard(sigma, "zero residue sigma")
    m = res(G1, R0 * H) / (2 * sigma)
    v = v0 + L * m
    P = T + H * a + v
    N0 = pos(((W * L**2) // R0 + L * a) * m - (G1 // (R0 * H)) / 2)
    for c in [v, N0]:
        check_gap(c, d)
    lam = -2 * m
    D = R0 + lam

    def f(n):
        N = N0 + L * n
        gamma = 2 * n - 2 * a * lam
        return Y - D * (P**2 - H**2 * K - 2 * H * N - N**2 / K) - R0 * P * gamma

    check_gap(f(zero), 4 * d)
    return d, H, L, T, h, K, R0, W, lam, P, a, v, N0, f


def B_step(Y, params):
    d, H, L, T, h, K, R0, W, lam, P, a, v, N0, f = shared(Y, params)
    q = u
    equation = q * q - K
    # Use 1/q = q/K and q^2=K in the scalar algebra. The quotient
    # projections below are chosen so the first steps need no root.
    xi_q = res(f(zero), T) / h
    D0 = f(zero) // H
    w0 = pos((D0 - (R0 + N0 / K) * xi_q) // L)
    check_gap(w0, d)

    def consistency(z, slot):
        N = N0 + L * z
        w = w0 + (2 * N0 * z + L * z**2) / K
        y = f(z) // H - (R0 + N / K) * (xi_q - 2 * a * z) - (L + a + q) * w
        return at(y, slot) - at(y, d) * at(L, slot)

    def polynomial(slot):
        c = consistency(zero, slot)
        b = (consistency(one, slot) - consistency(-one, slot)) / 2
        return consistency(one, slot) - b - c, b, c

    A1, B1, C1 = polynomial(d - 2)
    A2, B2, C2 = polynomial(d - 3)
    div = A1 * B2 - A2 * B1
    guard(div, "singular B line")
    n = (A2 * C1 - A1 * C2) / div
    guard(not (A1 * n**2 + B1 * n + C1 - consistency(n, d - 2)), "quadratic B")
    N = N0 + L * n
    xi_q -= 2 * a * n
    w = w0 + (2 * N0 * n + L * n**2) / K
    raw = f(n) - R0 * (H + N / K) * xi_q - (P + (H * K + N) * (q / K)) * w
    rem, co, slots = last_rows(raw, H, T, d)
    # Identities specialized to the two roots, checked by remainders.
    for i in range(3 * d - 1, 4 * d + 1):
        guard(not at(rem, i).numer % equation.numer, "unremoved B row")
    # Keep one of the two leading conditions instead of the row
    # used to eliminate the square. A1 is a generic guard.
    guard(A1, "zero B quadratic term")
    slots = [3 * d - 2] + [i for i in slots if i != 3 * d - 3]
    return Step(
        "B",
        equation,
        {i: at(rem, i) for i in slots},
        {
            "H": H,
            "L": L,
            "K": K,
            "q": q,
            "N": N,
            "w": w,
            "a": a,
            "v": v,
            "lam": lam,
            "W": W,
            "xi_q": xi_q,
            "n": n,
            "gamma": 2 * n - 2 * a * lam,
            "weights": co,
        },
        (one / div, *co),
    )


def C_step(Y, params):
    d, H, L, T, _h, K, R0, W, lam, _P, a, v, N0, f = shared(Y, params)
    n = u
    A = at(H, 2 * d - 2)
    guard(2 * at(L, d - 2) - A, "linear C equation")
    col = W * L - H * at(W, d)
    guard(col.degree() == 2 * d - 2, "singular C readout")
    b = f(n)
    xi = at(b, 4 * d)
    b -= R0 * H * xi
    equation = at(b, 4 * d - 2)
    guard(equation.numer.degree() == 2, "bad C eliminant")
    cols = [T, *[R0 * x**j for j in range(d - 2, 0, -1)], H, col]
    rem, co = reduce_rows(b, cols)
    pivots = {z.degree() for z in cols}
    slots = [
        i
        for i in range(4 * d - 2)
        if i not in pivots and i not in [0, *positive_gap(d)]
    ]
    return Step(
        "C",
        equation,
        {i: at(rem, i) for i in slots},
        {
            "H": H,
            "L": L,
            "K": K,
            "N": N0 + L * n,
            "a": a,
            "v": v,
            "lam": lam,
            "W": W,
            "xi": xi,
            "n": n,
            "gamma": 2 * n - 2 * a * lam,
            "weights": co,
        },
        tuple(co),
    )


def transitions(coeff, params):
    """One exact test for each separately supplied prefix.

    coeff is an ascending rational target coefficient list.
    params maps a chart name to its 2d-3 rational prefix parameters.
    No assertion on other parameter values follows from failure.
    """
    Y, _, _ = monic_target(coeff)
    for name, prefix in params.items():
        solver = {"A": A_step, "B": B_step, "C": C_step}[name]
        try:
            result = solver(Y, prefix)
            counts = result.counts()
            yield name, result, counts
        except Exceptional as exc:
            yield name, None, str(exc)
