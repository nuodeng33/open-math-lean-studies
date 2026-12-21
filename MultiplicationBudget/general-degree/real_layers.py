"""Conditional real descent on rational register spaces of the endpoint charts.

Input polynomials use the SymPy symbol x and exact rational coefficients.
Keep the full final space, including X. The input is a generic candidate
from the indicated complex history. This module does not enumerate other
spaces containing a given output. Degeneracies can raise ValueError.
"""

from itertools import combinations_with_replacement as sym_pairs
from random import Random

import sympy as s

from parallel_counts import five, nine, signs
from recover_triple import spectral_count

x, t, v = s.symbols("x t v")


def require(test, condition):
    if not test:
        raise ValueError(condition)


def registers(key, seed=12, marks=()):
    from canonical_layers import charts

    rng = Random(seed)
    V = [x]
    labels = [1]

    def line(a):
        return V[labels.index(a)] + sum(
            z * rng.randrange(-15, 16) for z, h in zip(V, labels) if h < a
        )

    for step, (a, b) in enumerate(charts[key], 1):
        y = line(a)
        z = line(b)
        f = s.expand((y * y + z * z) / 2 if step in marks else y * z)
        label = a + b
        if label in labels:
            f -= V[labels.index(label)]
            label = max(
                a + max([0] + [k for k in labels if k < b]),
                b + max([0] + [k for k in labels if k < a]),
            )
        V.append(s.expand(f))
        labels.append(label)
    return V


def columns(A):
    polys = [s.Poly(f, x, domain=s.QQ) for f in A]
    m = max(h.degree() for h in polys)
    return s.Matrix.hstack(
        *[s.Matrix(h.all_coeffs()[::-1] + [0] * (m - h.degree())) for h in polys]
    )


def flat(A):
    return s.Matrix([A[i, j] for i, j in sym_pairs(range(A.rows), 2)])


def pencil(U, Y):
    n = len(U)
    pairs = list(sym_pairs(range(n), 2))
    A = columns([U[i] * U[j] for i, j in pairs] + U + list(Y))
    M, piv = A.rref()
    if max(piv) >= len(pairs) + n:
        raise ValueError("outside the old product space")

    def one(j):
        Q = s.zeros(n)
        for k, (i, h) in enumerate(pairs):
            c = M[piv.index(k), j] if k in piv else -int(k == j)
            Q[i, h] = Q[h, i] = s.Rational(c) / (1 if i == h else 2)
        return Q

    ker = [one(i) for i in range(len(pairs) + n) if i not in piv]
    lifts = [one(i) for i in range(M.cols - len(Y), M.cols)]
    return ker, lifts


def projection(ker):
    A = s.Matrix.hstack(*(flat(M) for M in ker))
    return s.Matrix.hstack(*A.T.nullspace()).T


def single_head(U, Y):
    ker, lifts = pencil(U, Y)
    require(all(not M[:, -1].norm() for M in ker), "head not fixed")
    n = len(U) - 1
    coeffs = [s.S.One, t, v][: len(Y)]
    Q = sum((a * M for a, M in zip(coeffs, lifts)), s.zeros(n + 1))
    require(Q[-1, -1] == 1, "unnormalized square")
    cen = Q[:-1, -1]
    R = (cen * cen.T - Q[:-1, :-1]).applyfunc(s.expand)
    ker = [M[:-1, :-1] for M in ker]
    V = R[:, -1]
    p = V[-1]
    L = s.Matrix.hstack(*(M[:, -1] for M in ker)).columnspace()
    require(len(L) == 1 and L[0][-1] == 0, "lower ambiguity not one-dimensional")
    k = L[0]
    E = projection(ker)
    a = E * flat(k * k.T)
    b = E * flat(k * V.T + V * k.T)
    c = E * flat(V * V.T - p * R)
    j0 = next((i for i, a0 in enumerate(a) if a0), None)
    require(j0 is not None, "vanishing quadratic coefficient")
    # Eliminate the same scalar lambda in every coefficient. Taking
    # all pairs also detects spurious simultaneous zero denominators.
    den = [s.expand(b[j] * a[j0] - b[j0] * a[j]) for j in range(len(a))]
    num = [s.expand(c[j0] * a[j] - c[j] * a[j0]) for j in range(len(a))]
    j1 = next((i for i, e in enumerate(den) if e), None)
    require(j1 is not None, "missing linear recovery")
    D, N = den[j1], num[j1]
    tests = [s.expand(a[j0] * N**2 + b[j0] * N * D + c[j0] * D**2)]
    for d0, n0 in zip(den, num):
        tests.extend(
            [
                s.expand(d0 * N - n0 * D),
                s.expand(a[j0] * n0**2 + b[j0] * n0 * d0 + c[j0] * d0**2),
            ]
        )
    tests = [z for z in tests if z]
    if len(Y) == 1:
        require(p and D and not tests, "outside regular singleton chart")
        return int(bool(p > 0))
    return reduce_count(tests, [t, v][: len(Y) - 1], p, D, len(Y))


def reduce_count(equations, variables, sign, guard, b):
    if len(variables) == 1:
        g = s.Poly(s.gcd_list(list(equations)), variables[0], domain=s.QQ)
    else:
        # First triple at twelve products, a projective plane.
        basis = s.groebner(list(equations), *variables, domain=s.QQ, order="grevlex")
        require(basis.is_zero_dimensional, "nonfinite layer fiber")
        B = basis.fglm("lex")
        require(
            len(B.polys) == 2
            and B.polys[0].degree(variables[0]) == 1
            and B.polys[1].degree(variables[0]) == 0,
            "change the pencil projection",
        )
        sign = B.reduce(s.expand(sign))[1]
        guard = B.reduce(s.expand(guard))[1]
        g = s.Poly(B.polys[1].as_expr(), variables[-1], domain=s.QQ)
    sign = s.Poly(sign, variables[-1], domain=s.QQ)
    guard = s.Poly(guard, variables[-1], domain=s.QQ)
    g = g.sqf_part()
    # Only the open on which b recovered complex directions survive.
    # The generic secant bound is required here.
    g = g.exquo(g.gcd(guard * sign))
    require(g.degree() == b, "exceptional direction intersection")
    return signs(g, sign)[1]


def two_heads(U, Y):
    ker, Qs = pencil(U, Y)
    n = len(U) - 2
    require(not any(K[-2:, -2:].norm() for K in ker), "moving top form")
    data = [M[-2:, :n] for M in ker]
    D = s.Matrix.hstack(*[s.Matrix(z).reshape(2 * n, 1) for z in data])
    ind = D.rref()[1]
    if len(ind) > 1:
        raise ValueError("more than one moving relation")
    basis = [
        sum((r * M for r, M in zip(h, ker)), s.zeros(n + 2))[:n, :n]
        for h in D.nullspace()
    ]
    P = projection(basis)
    Q = Qs[0] + t * Qs[1] if len(Qs) == 2 else Qs[0]
    A = Q[-2:, -2:]
    det = s.expand(A.det())
    if ind:
        Q = Q + v * ker[ind[0]]
    B = Q[:n, -2:]
    C = Q[:n, :n]
    residue = (P * flat(C * det - B * A.adjugate() * B.T)).applyfunc(s.expand)
    if len(Y) == 1:
        require(not ind and not residue.norm() and det, "singular last gate")
        return int(bool(det < 0))
    if not ind:
        return reduce_count(list(residue), [t], -det, s.S.One, 2)
    # One moving cross relation. Solve the shared shift by two rows,
    # then check the equations, using minors of degree at most eight.
    a, b, c = [s.Matrix([r.coeff(v, i) for r in residue]) for i in (2, 1, 0)]
    for i in range(len(a)):
        for j in range(i):
            den = s.expand(a[i] * b[j] - b[i] * a[j])
            if not den:
                continue
            num = a[j] * c[i] - a[i] * c[j]
            sq = b[i] * c[j] - b[j] * c[i]
            tests = [s.expand(num**2 - den * sq)]
            tests.extend(s.expand(r) for r in (a * sq + b * num + c * den))
            return reduce_count(tests, [t], -det, den, 2)
    raise ValueError("no independent pair for the moving relation")


def critical(U, Y, first):
    # Coordinates of a general affine pencil, based on its monic head.
    Z = Y[0] + t * Y[1]
    if first:
        H = U[3] + U[4].coeff(x, 5) * x**4 + U[4].coeff(x, 3) * x**2
        H = s.expand(H)
        T = s.expand(H * x)
        basis = [
            T * T,
            T * H,
            T * x**4,
            T * x**2,
            H**2,
            H * x**4,
            H * x**2,
            x**6,
            x**5,
            x**3,
        ]
        M = columns(basis + U + Y)
        R, piv = M.rref()
        require(len(piv) == 15, "incomplete quotient")
        a, b, c, h, g, i, j, k, l1 = [
            (R[d, -2] + t * R[d, -1]) / (1 if d == 4 else 2) for d in range(1, 10)
        ]
        A, B, C = [H.coeff(x, d) / 2 for d in (6, 5, 3)]
        F, p, z, *_ = nine(a, b, c, h, g, i, j, k, l1, A, B, C)
        require(
            F.is_sqf and F.degree() == 9 and F.gcd(p * z).degree() == 0,
            "nongeneric nonic",
        )
        return signs(F, p)[1]
    R, H = U[-2:]
    L = 0
    for P in U[-2::-1]:
        L += P * s.expand(Z - H * L).coeff(x, 12 + s.degree(P, x))

    def reduce(y):
        y = s.expand(y)
        for j in U[::-1]:
            y = s.expand(y - j * y.coeff(x, s.degree(j, x)))
        return s.Matrix([y.coeff(x, i) for i in (10, 8, 7, 5, 3)])

    M = s.Matrix.hstack(*(reduce(L * g) for g in U[:-1]), reduce(Z - H * L))
    F, q = five(M)
    require(
        F.degree() == 5 and F.is_sqf and F.gcd(q).degree() == 0, "nongeneric quintic"
    )
    return int(F.count_roots(-s.oo, s.oo))


def one_use(U, Y):
    U = sorted(U, key=lambda v: s.degree(v, x))
    ker, Qs = pencil(U, Y)
    require(all(not M[:, -1].norm() for M in ker), "moving high entry")
    Q = Qs[0]
    require(Q[-1, -1] == 0, "head used twice")
    L = sum(2 * c * f for c, f in zip(Q[:-1, -1], U[:-1]))
    M = columns(U + [f * L for f in U[:-1]] + [Y[0] - L * U[-1]])
    require(M.cols - 1 not in M.rref()[1], "outside complex one-use chart")
    return 1


def last_three(U, Y):
    ker, Qs = pencil(U, Y)
    require(all(not M[:, -3:].norm() for M in ker), "moving top projection")
    A = Qs[0][-3:, -3:]
    j = A.rref()[1]
    require(len(j) == 2, "degenerate last product")
    return int(bool(A.extract(j, j).det() < 0))


def ordered(V):
    D = {}
    for f in V:
        f = s.expand(f)
        f -= f.coeff(x, 0)
        while f:
            d = s.degree(f, x)
            if d not in D:
                D[d] = s.expand(f / f.coeff(x, d))
                break
            f = s.expand(f - D[d] * f.coeff(x, d))
    for d in sorted(D):
        for k in sorted(j for j in D if j < d):
            D[d] = s.expand(D[d] - D[k] * D[d].coeff(x, k))
    return D


def prepare(key, V):
    D = ordered(V)
    require(4 in D, "missing quartic")
    c = D[4].coeff(x, 3) / 4
    if c:
        D = ordered([f.subs(x, x - c) for f in D.values()])
    labels = {
        "6A": [1, 2, 4, 8, 12, 16, 32],
        "6B": [1, 2, 4, 8, 12, 20, 32],
        "6C": [1, 2, 4, 8, 12, 24, 32],
        "7": [1, 2, 4, 8, 12, 24, 20, 44],
        "9": [1, 2, 4, 8, 9, 18, 17, 36, 35, 72],
        "9II": [1, 2, 4, 6, 12, 18, 16, 36, 34, 72],
        "11I": [1, 2, 4, 8, 9, 18, 17, 36, 35, 72, 71, 108],
        "11II": [1, 2, 4, 6, 12, 18, 16, 36, 34, 72, 70, 108],
        "12": [1, 2, 4, 8, 12, 16, 32, 28, 24, 64, 60, 56, 128],
    }
    require(sorted(D) == sorted(labels[key]), "wrong pivot set")
    return [D[d] for d in labels[key]]


def through_twelve(W):
    # The only real guard needed in the generic six-to-twelve step.
    Q, R, H = W[2:5]
    a = R.coeff(x, 5)
    require(a and R == x**6 + a * x**5 + R.coeff(x, 3) * x**3, "sextic constraints")
    mean = R
    for k in [4, 2, 1]:
        mean += s.expand(H - mean**2).coeff(x, 6 + k) * x**k / 2
    z = s.expand(mean**2 - H)
    require(s.degree(z, x) <= 6, "incompatible twelfth-degree representative")
    require(z.coeff(x, 5) - a * z.coeff(x, 6), "exceptional discriminant")
    require(Q == x**4, "quartic centering")


def profile(key, V):
    """List (incoming positive dimension, width, split direction count).

    Requires a general real space in the stated complex chart, not merely
    a matching pivot sequence. Decisions are conditional on that premise.
    """
    W = prepare(key, V)
    report = []

    def step(n, b, test, *args):
        k = test(W[:n], W[n : n + b], *args)
        report.append((n, b, k))

    if key in ("9", "9II", "11I", "11II"):
        first = key in ("9", "11I")
        if first:
            require(not W[3].coeff(x, 7), "octic gap")
            step(4, 1, one_use)
        else:
            through_twelve(W)
        step(5, 2, critical, first)
        step(7, 2, two_heads)
        if len(W) == 10:
            step(9, 1, two_heads)
        else:
            step(9, 2, two_heads)
            step(11, 1, one_use)
    else:
        require(not W[3].coeff(x, 7), "octic gap")
        step(4, 1, one_use)
        if key == "7":
            step(5, 2, single_head)
            step(7, 1, one_use)
        elif key == "12":
            step(5, 1, one_use)
            step(6, 3, single_head)
            report.append((9, 3, spectral_count(W[:9], W[9:12])))
            step(12, 1, last_three)
        else:
            step(5, 1, single_head if key == "6C" else one_use)
            step(6, 1, single_head if key == "6A" else one_use)
    return report


def test():
    for key, mark in [
        ("6A", 6),
        ("6B", None),
        ("6C", 5),
        ("7", 5),
        ("9", 7),
        ("9II", 7),
        ("11I", 9),
        ("11II", 9),
        ("12", 9),
    ]:
        for marks in [(), (mark,)] if mark else [()]:
            W = registers(key, marks=marks)
            # Hide the original basis by dense invertible linear combinations.
            # A cyclic shift of this list is harmless as well.
            W = [f + sum(W) for f in W][::-1]
            result = profile(key, W)
            ok = all(k >= b for _, b, k in result)
            print(
                key,
                marks,
                [str(k) + "/" + str(b) for _, b, k in result],
                ok,
                flush=True,
            )
            if ok != bool(not marks):
                raise ArithmeticError((key, marks, result))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions")
    test()
