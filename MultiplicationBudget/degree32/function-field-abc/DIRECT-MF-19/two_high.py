"""Real two-parameter limit and uniform perturbation bounds for TWO-HIGH.md."""

from itertools import chain, pairwise

import fourteen as base
from flint import arb, arb_mat, arb_poly, arb_series, ctx, fmpq_mpoly_ctx
from flint import fmpq as Q

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")

N = 7
ORDER = 32
R = fmpq_mpoly_ctx.get(("x", "y", "z", "b", "w", "g", "m", "v"))
x, y, z, b, w, g, m, v = R.gens()
BOUNDS = (8, 2, 1, 32, 128, 32, 8)
DELTA = Q(1, 2**88)
RADIUS = Q(1, 2**33)


def system(sign):
    """Build the principal equations and majorize *every* discarded monomial."""
    rows, kk = base.equations()
    S = base.S
    P = S[14] - 4 * base.a
    Q0 = S[13] - 4 * base.b
    f = Q0 * base.U + P * base.W
    h = kk + f + base.b * base.U + base.a * base.W
    assert base.U * rows[7] == base.W * rows[6] - h * rows[5]
    T = S[11] + 3 * (P * Q0 - S[13] * S[14]) / 4
    hl = 2 * base.U * base.W * T + kk * (kk + f)
    hp = 2 * base.U * base.W * T + 2 * kk * f + 3 * kk**2
    raw = rows[:7] + [kk, hl, hp]
    weights = [8, 6, 7, 4, 8, 3, 2] + list(range(16, 1, -1)) + list(range(21, 8, -1))
    # d is the scaling exponent and o counts the minimum odd factors.
    leading = []
    for poly, d, o in zip(
        raw, (3, 7, 4, 5, 9, 9, 10, 1, 2, 2), (1, 0, 1, 1, 1, 1, 1, 1, 2, 2)
    ):
        F = base.change(poly, {5: (S[13] - base.b) / 4, 6: (S[14] - base.a) / 4})
        out = R.constant(0)
        loss = Q(0)
        for powers, c in F.terms():
            assert not powers[23] and not any(powers[35:])
            assert sum(i * j for i, j in zip(powers, weights)) == 2 * d + 7 * o
            odd = sum(i for i, j in zip(powers, weights) if j % 2)
            assert odd >= o and (odd - o) % 2 == 0
            j = sum(powers[22:35])
            # Here the seven names denote exponents in the original row.
            K, U, W, L, G, q, p = powers[:7]
            a = 4 * (K - j) + 3 * U + 2 * L + 4 * G - 2 * q + p - d
            exps = (K - j, L, U, q, W, G, a)
            coeff = c * Q(2) ** (8 * (j - K - W) - 4 * (U + L) - 12 * G)
            extra = (
                sum(powers[7:35])
                - powers[16]
                - powers[18]
                - powers[20]
                + (odd - o) // 2
            )
            if extra:
                # Value plus row sum of absolute first partial derivatives.
                bound = abs(coeff)
                for i, (h, e) in enumerate(zip(BOUNDS, exps)):
                    assert e >= 0 or i in (0, 6)
                    bound *= h**e if e >= 0 else (4 if i == 0 else 1) ** (-e)
                loss += bound * (1 + 4 * sum(map(abs, exps))) * DELTA ** (extra - 1)
            else:
                assert min(exps) >= 0
                term = coeff * v ** powers[18] * (sign * (1 - v**2)) ** powers[20]
                for var, e in zip(R.gens(), exps):
                    term *= var**e
                out += term
        assert loss < 2**22
        leading.append(out)
    T0 = v * m + 3 * b / 4
    B0 = 3 * v * m / 16 - sign * (1 - v**2) * m**2 / 64 + Q(1, 2) + 5 * b / 64
    assert leading[7] == T0 * y / 16 - B0 / 2 - b * z / 16 - w / 256
    return leading[:7], [x, z, w, m, *leading[7:]]


def matrix(a, b):
    bt = list(zip(*b))
    return [[sum(i * j for i, j in zip(r, c)) for c in bt] for r in a]


def evaluate(polys, point):
    """Simultaneous sparse evaluation in arb, arb_series or arb_poly."""
    powers = {(0,) * 8: point[0] ** 0}

    def monomial(a):
        if a not in powers:
            t = a.index(max(a))
            rest = list(a)
            rest[t] -= 1
            powers[a] = monomial(tuple(rest)) * point[t]
        return powers[a]

    return [sum(monomial(a) * c for a, c in row) for row in polys]


def values(polys, point, angle):
    r = evaluate(polys, [*point, angle])
    return r[:N], [r[N + i * N : N + (i + 1) * N] for i in range(N)], r[N + N * N :]


def predictor(polys, seed, a, h):
    # Only to generate dyadic trial coefficients. The proof starts afresh below.
    s = list(seed)
    for _ in range(4):
        r, J, _ = values(polys, s, arb(a))
        correction = arb_mat(J).solve(arb_mat([[t] for t in r])).entries()
        s = [(t - c).mid() for t, c in zip(s, correction)]
    _, J, _ = values(polys, s, arb(a))
    inverse = arb_mat(J).inv().mid().tolist()
    X = [arb_series([t], ORDER) for t in s]
    B = [[arb_series([t], ORDER) for t in row] for row in inverse]
    angle = arb_series([a, h], ORDER)
    for _ in range(5):
        r = evaluate(polys[:N], [*X, angle])
        X = [xi - sum(t * u for t, u in zip(row, r)) for xi, row in zip(X, B)]
        _, J, _ = values(polys, X, angle)
        term = matrix(matrix(B, J), B)
        B = [[2 * u - vv for u, vv in zip(r1, r2)] for r1, r2 in zip(B, term)]

    def poly(f):
        return arb_poly([c.mid() for c in f.coeffs()])

    return [poly(t) for t in X], [[poly(t) for t in row] for row in B]


def norm(poly):
    return sum(abs(c) for c in poly.coeffs())


def verify(polys, majorants, seed, a, h):
    X, B = predictor(polys, seed, a, h)
    assert all(t.degree() < ORDER for t in chain(X, *B))
    # All computations from this point use complete polynomials, no series cuts.
    radius = arb(RADIUS)
    error = arb(2**22 * DELTA)
    bound = [norm(t) + radius for t in X]
    assert 2**30 * error == radius / 8
    assert all(t < c for t, c in zip(bound, BOUNDS))
    assert 2 * X[0][0] - bound[0] > Q(1, 4)
    assert 2 * abs(X[6][0]) - bound[6] > 1
    r, J, guards = values(polys, X, arb_poly([a, h]))
    assert len(guards) == len(X) == len(B) == N
    major = evaluate(majorants, bound + [arb(1)])
    for i, (row, bj) in enumerate(zip(B, matrix(B, J))):
        nr = [norm(t) for t in row]
        shift = norm(sum(t * u for t, u in zip(row, r)))
        assert sum(nr) < 2**30 and shift < radius / 4
        slope = sum(norm(t - int(i == j)) for j, t in enumerate(bj))
        assert slope + radius * sum(t * u for t, u in zip(nr, major[:N])) < Q(1, 128)
    for t, u in zip(guards, major[N:]):
        assert 2 * abs(t[0]) - norm(t) > u * radius + Q(1, 2**14)
    return [t(1).mid() for t in X]


def build(sign):
    F, guards = system(sign)
    polys = F + [p.derivative(i) for p in F for i in range(N)] + guards

    def deriv(p):
        return sum(p.derivative(i) for i in range(N))

    def terms(ps):
        return [[(a, arb(c)) for a, c in p.terms()] for p in ps]

    pos = [R.from_dict({a: abs(c) for a, c in p.terms()}) for p in F + guards]
    major = [deriv(deriv(p)) for p in pos[:N]] + [deriv(p) for p in pos[N:]]
    return terms(polys), terms(major)


# Grid numerators in units of 1/32. Seed denominators 10^8.
ARCS = [
    (
        1,
        [0, 1, 2, 3, 4, 5, 6, 8, 10, 14, 18, 26, 32],
        [152395822, 100043036, -8372242, 684287649, 345023682, -1215383885, -478681011],
    ),
    (
        -1,
        [0, 4, 12, 16, 20],
        [
            47327097,
            50341266,
            13250210,
            -2003685713,
            -3347284278,
            1103989163,
            -643990407,
        ],
    ),
    (
        -1,
        [32, 28, 24, 22, 20],
        [
            297113783,
            -44329196,
            -68446336,
            347767588,
            -9462367347,
            -841513256,
            -156969813,
        ],
    ),
]


if __name__ == "__main__":
    ctx.prec = 192
    ctx.cap = ORDER
    covered = {1: set(), -1: set()}
    for sign, grid, integers in ARCS:
        polys, majorants = build(sign)
        seed = [arb(Q(t, 10**8)) for t in integers]
        for lo, hi in pairwise(grid):
            assert 0 <= lo <= 32 and 0 <= hi <= 32 and lo != hi
            seed = verify(polys, majorants, seed, Q(lo, 32), Q(hi - lo, 32))
            covered[sign].update(range(min(lo, hi), max(lo, hi)))
        print("Sign", sign, "passed", len(grid) - 1, "closed intervals", flush=True)
    assert covered[1] == covered[-1] == set(range(32))
    print("TWO-HIGH OK. Both signs, full [0,1], Jacobians and gate guards.")
