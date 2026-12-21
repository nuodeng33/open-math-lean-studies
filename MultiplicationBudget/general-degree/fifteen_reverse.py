"""Independent Arb certificate for degree 70 + 15*k, with reverse derivatives.

Run python -B fifteen_reverse.py [path/to/stride15-seeds.json]
Only the seed and fixed scalar lists are read from the data. This check uses
its own point proposals, differentiation direction and interval radii.
"""

import json
import sys
from pathlib import Path

from flint import arb, arb_mat, ctx


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def reverse(values, fixed):
    """Ascending coefficients of degree below n and their derivative rows."""
    n = len(values)
    tape = []

    class Node:
        __slots__ = ("index", "x")

        def __init__(self, x, *edges):
            self.x = x
            self.index = len(tape)
            tape.append(edges)

        def __add__(a, b):
            if a is zero:
                return b
            if b is zero:
                return a
            return Node(a.x + b.x, (a.index, one.x), (b.index, one.x))

        def neg(a):
            return zero if a is zero else Node(-a.x, (a.index, -one.x))

        def __sub__(a, b):
            return a + b.neg()

        def __mul__(a, b):
            if a is zero or b is zero:
                return zero
            if a is one:
                return b
            if b is one:
                return a
            return Node(a.x * b.x, (a.index, b.x), (b.index, a.x))

        def sqrt(a):
            root = a.x.sqrt()
            return Node(root, (a.index, 1 / (2 * root)))

        def inv(a):
            r = 1 / a.x
            return Node(r, (a.index, -r * r))

    z = [Node(x) for x in values]
    zero, one = Node(arb(0)), Node(arb(1))
    half = Node(arb((1, -1)))
    gates = []

    def add(*polys):
        out = [zero] * max(map(len, polys))
        for p in polys:
            for i, a in enumerate(p):
                out[i] = out[i] + a
        return out

    def scale(p, c):
        return [a * c for a in p]

    def subtract(p, q):
        return add(p, [a.neg() for a in q])

    def row(coeffs, polys):
        return add(*(scale(p, c) for c, p in zip(coeffs, polys, strict=True)))

    def product(p, q):
        gates.append(len(p) + len(q) - 2)
        out = [zero] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            if a is zero:
                continue
            for j, b in enumerate(q):
                out[i + j] = out[i + j] + a * b
        return out

    def coeff_product(p, q, i):
        # Free scalar preparation for removing one old pivot.
        return sum((a * q[i - j] for j, a in enumerate(p) if 0 <= i - j < len(q)), zero)

    def monic(p, degree):
        # The discarded coefficients and the leading unit are identities.
        require(
            p[degree].x.contains(1) and all(a.x.contains(0) for a in p[degree + 1 :]),
            "structural degree identity",
        )
        return p[:degree] + [one]

    # First four gates in actual product form.
    X = [zero, one]
    t, a, c, d, b, u, v = z[:7]
    S = product(X, X)
    Q = product(S, add(S, scale(X, t)))
    R = subtract(product(X, add(Q, scale(S, a + t * t))), scale(Q, t))
    R = monic(R, 5)
    # The X^4 terms cancel identically.
    require(R[4].x.contains(0), "quintic form")
    R[4] = zero
    H0 = product(
        add(R, scale(Q, c), scale(X, u)), add(R, scale(Q, d), scale(S, b), scale(X, v))
    )
    H = subtract(H0, row([H0[5], H0[4], H0[2]], [R, Q, S]))
    H = monic(H, 10)
    for i in (5, 4, 2):
        require(H[i].x.contains(0), "degree-ten reduction")
        H[i] = zero

    W = [R, Q, S, X]
    V = [H] + W
    U = row(z[7:11], W)
    U0 = row(z[11:15], W)
    U1 = row(z[15:19], W)
    L = add(R, row(z[19:22], W[1:]))
    first = z[22].sqrt()

    # Two actual evaluations, then the free old corrections.
    def first_gate(w):
        mean = add(H, U, scale(L, w))
        delta = add(U0, scale(U1, w))
        return product(add(mean, delta), subtract(mean, delta))

    plus, minus = first_gate(first), first_gate(first.neg())
    B = scale(add(plus, minus), half)
    D = scale(subtract(plus, minus), half * half * first.inv())
    for i, p in zip((10, 5, 4, 2), V[:-1], strict=True):

        def at(l, r, i=i):
            return coeff_product(l, r, i)

        bcor = at(U, U) - at(U0, U0) + z[22] * (at(L, L) - at(U1, U1))
        dcor = at(U, L) - at(U0, U1)
        B = subtract(B, scale(p, bcor))
        D = subtract(D, scale(p, dcor))
    B, D = monic(B, 20), monic(D, 15)

    A = add(B, row(z[23:29], [D] + V))
    C = add(D, row(z[35:40], V))
    F = add(scale(D, z[29]), row(z[30:35], V))
    J = add(scale(H, one - z[29]), row(z[40:44], W))
    second = z[44].sqrt()

    def second_gate(w):
        return product(add(A, scale(F, w)), add(C, scale(J, w)))

    plus, minus = second_gate(second), second_gate(second.neg())
    P = monic(scale(add(plus, minus), half), 35)
    E = monic(scale(subtract(plus, minus), half * second.inv()), 30)
    basis = [P, E, B, D] + V + [[one]]
    M = add(P, row(z[45:53], basis[1:-1]))
    N = add(E, row(z[53:60], basis[2:-1]))
    Y = add(product(add(M, N), subtract(M, N)), row(z[60:70], basis))
    Y = monic(Y, 70)
    prior = []
    fixed_pos = 0
    for j in range(70, n, 15):
        T = add(D, row(z[j : j + 6], V + [[one]]))
        correction = row(z[j + 6 : j + 15], [P, E, B] + V + [[one]])
        for old in prior:
            correction = add(correction, scale(old, Node(fixed[fixed_pos])))
            fixed_pos += 1
        prior.append(Y)
        Y = monic(add(product(Y, T), correction), j + 15)
    require(fixed_pos == len(fixed), "unused fixed coefficient")
    require(
        gates == [2, 4, 5, 10, 20, 20, 35, 35] + list(range(70, n + 1, 15)),
        "gate count or degree",
    )

    value = arb_mat(n, 1, [y.x for y in Y[:n]])
    rows = []
    for y in Y[:n]:
        adj = [None] * len(tape)
        adj[y.index] = arb(1)
        for j in range(y.index, n - 1, -1):
            h = adj[j]
            if h is not None:
                for k, coeff in tape[j]:
                    a0 = h * coeff
                    adj[k] = a0 if adj[k] is None else adj[k] + a0
        rows.append([a0 if a0 is not None else arb(0) for a0 in adj[:n]])
    return value, arb_mat(rows)


def proposal(seed, fixed):
    z = [(arb(k) / 10**17).mid() for k in seed]
    for _ in range(3):
        f, J = reverse(z, fixed)
        step = J.solve(f)
        z = [(c - step[i, 0]).mid() for i, c in enumerate(z)]
    return z


def norm_upper(M):
    rows = [sum(abs(a).abs_upper() for a in row).abs_upper() for row in M.tolist()]
    require(all(r.is_finite() and r.is_exact() for r in rows), "invalid row bound")
    return max(rows)


def verify(z, fixed, radius_bits, inverse_bits, error_bits, contraction_bits):
    n = len(z)
    require(all(c.is_finite() and c.is_exact() for c in z), "need a point")
    rad = arb((1, -radius_bits))
    box = [c + arb(0, rad) for c in z]
    require(all(box[j] > arb((1, -8)) for j in (22, 44)), "split guard")
    f, J = reverse(z, fixed)
    A = J.inv().mid()
    require(all(a.is_finite() and a.is_exact() for a in A.entries()), "fixed matrix")
    _, DJ = reverse(box, fixed)
    ident = arb_mat([[int(i == j) for j in range(n)] for i in range(n)])
    bounds = [norm_upper(A), norm_upper(A * f), norm_upper(ident - A * DJ)]
    print("dimension", n, "radius bits", radius_bits)
    print("squared spacings > 1/256")
    print("norms", [b.str(8) for b in bounds])
    for b, power in zip(
        bounds, (inverse_bits, -error_bits, -contraction_bits), strict=True
    ):
        require(b < arb((1, power)), f"test 2^{power} failed")
    target_bits = radius_bits + inverse_bits + 1
    require(
        error_bits > radius_bits + 2 and contraction_bits >= 2, "contraction margin"
    )
    print(
        f"inverse < 2^{inverse_bits}, displacement < 2^-{error_bits}, defect < 2^-{contraction_bits}"
    )
    print(f"certified target radius 2^-{target_bits}")


def check(
    seed,
    fixed=(),
    *,
    radius_bits=90,
    inverse_bits=32,
    error_bits=140,
    contraction_bits=2,
):
    """Check one degree using integers in units of 10^-17."""
    seed = list(map(int, seed))
    fixed = list(map(int, fixed))
    n = len(seed)
    require(n >= 70 and (n - 70) % 15 == 0, "wrong parameter count")
    k = (n - 70) // 15
    require(len(fixed) == k * (k - 1) // 2, "wrong fixed count")
    with ctx.workprec(320):
        coeffs = [arb((v * (1 << 224) // 10**17, -224)) for v in fixed]
        require(all(c.is_exact() for c in coeffs), "fixed constants must be exact")
        center = proposal(seed, coeffs)
        verify(center, coeffs, radius_bits, inverse_bits, error_bits, contraction_bits)


if __name__ == "__main__":
    path = (
        Path(sys.argv[1])
        if len(sys.argv) > 1
        else Path(__file__).with_name("stride15-seeds.json")
    )
    data = json.loads(path.read_text(encoding="utf-8-sig"))
    require(data, "empty input")
    for degree, item in sorted(data.items(), key=lambda p: int(p[0])):
        require(len(item["seed"]) == int(degree), "degree does not match seed")
        check(item["seed"], item["fixed"])
    print("PASS")
