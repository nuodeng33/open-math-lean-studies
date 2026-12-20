"""JOINT-SIGNS.md.  Run python -B joint_signs.py with assertions enabled."""

from contextlib import redirect_stdout
from io import StringIO
from itertools import pairwise
from pathlib import Path
from runpy import run_path

from flint import arb, arb_mat, ctx, fmpq_mat, fmpq_mpoly_ctx, fmpq_poly
from flint import fmpq as Q
from radial_six import upstream

if not __debug__:
    raise RuntimeError("Keep assertions enabled")


def coeff(f, g, j):
    return sum(
        f[i] * g[j - i] for i in range(max(0, j - len(g) + 1), min(j + 1, len(f)))
    )


def prod(f, g):
    return [coeff(f, g, j) for j in range(len(f) + len(g) - 1)]


def reciprocal(f, n):
    h = [f[0]]
    for j in range(1, n + 1):
        h.append(-coeff(f, h, j))
    return h


def shapes():
    # Descending powers.  All polynomials in this routine have A = 1 and Y = X^32.
    ring = fmpq_mpoly_ctx.get(("B", "D", "U", "V", "c", "w", "x", "y", "s", "d"))
    b, D, U, V, c, w, x, y, s, d = ring.gens()
    one = ring.constant(1)
    C = [one, 0, 1, b, D, 5 * b / 2, U, V, c]
    rem = reciprocal(C, 25)
    M = [one]
    for j in range(1, 13):
        M.append((rem[j] - coeff(M, M, j)) / 2)
    J = prod(M, rem)
    direction = [J[6], J[7], J[9] + J[7] + b * J[6]]

    def R(i):
        return rem[24 - i] - coeff(M, M, 24 - i)

    j7 = R(7) - R(9) - b * R(10) + (1 - D) * R(11)
    p6 = (D - 1) * R(10) + b * R(9) - R(6) + R(8)
    equations = [R(11), R(10), j7, p6, rem[25]]
    H = [one, 0, 1, b, 0, 5 * b / 2, 0, 0, 0]
    L = [one, 0, Q(-3, 2), -3 * b / 2, 0]
    for j in (4, 6, 7):
        H[j] = -coeff(prod(prod(H, H), H), prod(L, L), j) / 3
    m = prod(reciprocal(H, 13), reciprocal(H, 13))
    r = reciprocal(L, 13)
    n, p = coeff(m, r, 13), coeff(m, prod(r, r), 9) / 3
    assert p == 5 * b * (11 + 2 * b * b) / 6
    assert n == -11 * b * (7 + 10 * b * b) / 16
    h = 10 * b
    T = prod(H, L[:4] + [w])
    J = L[:4] + [3 * w]
    T[9] += p
    for j, z in enumerate(J):
        T[8 + j] += z * s
    T[10] += x
    T[11] += y
    T[12] += d
    rev = reciprocal(T, 25)
    equations += [
        h * n + p * p - h * p * w + h * h * w * w,
        rev[21],
        rev[22],
        rev[23],
        coeff(rev, J, 25),
    ]
    return equations, C, T, direction, p - 2 * h * w


def grid(z):
    den = 10**48
    return Q((z * den).floor(), den)


def limits():
    equations, C, T, direction, separation = shapes()
    jac = [[f.derivative(i) for i in range(10)] for f in equations]
    z = [
        Q(i, 10**10)
        for i in (
            26552222527,
            27007763572,
            -9302581761,
            94169637697,
            101934478354,
            24765344280,
            1006880312225,
            1429238705419,
            375224816526,
            -3463352182656,
        )
    ]

    def derivative(z):
        return fmpq_mat([[f(*z) for f in row] for row in jac])

    def residual(z):
        return fmpq_mat([[f(*z)] for f in equations])

    for _ in range(3):
        step = derivative(z).solve(residual(z))
        z = [grid(a - step[i, 0]) for i, a in enumerate(z)]
    B = derivative(z).inv()
    err = B * residual(z)
    radius = Q(1, 10**22)
    assert all(abs(err[i, 0]) < radius / 4 for i in range(10))
    ctx.prec = 320
    box = [arb(a, radius) for a in z]
    powers = [[a**j for j in range(30)] for a in box]

    def value(f):
        if isinstance(f, (int, Q)):
            return arb(f)
        v = arb(0)
        for m, a in f.to_dict().items():
            term = arb(a)
            for i, j in enumerate(m):
                if j:
                    term *= powers[i][j]
            v += term
        return v

    J = arb_mat([[value(f) for f in row] for row in jac])
    U = arb_mat(B) * J
    assert all(
        sum(abs(U[i, j] - int(i == j)) for j in range(10)) < Q(1, 4) for i in range(10)
    )
    print("Ten equations, inverse residual < 1/4 radius, contraction < 1/4.")
    print([float(x) for x in z])
    assert value(separation) < 0
    b = box[0]
    assert 2 < b < 3
    C, T = [value(f) for f in reversed(C)], [value(f) for f in reversed(T)]
    V = [value(f) for f in direction]
    normal = [5 * b / 2, arb(Q(5, 2)), arb(-1)]

    def dot(f, g):
        return sum(x * y for x, y in zip(f, g, strict=True))

    def mod(poly):
        work = [arb(0)] * 32 + [arb(1)]
        for j in range(32, len(poly) - 2, -1):
            f = work[j]
            for i, a in enumerate(poly):
                work[j - len(poly) + 1 + i] -= f * a
        return work[: len(poly) - 1]

    rb, rc = mod(T), mod(C)
    delta = [rb[i] - rb[8] * C[i] - rc[i] for i in (6, 5, 3)]
    denom = dot(normal, V)
    beta = -dot(normal, delta) / denom
    db = delta[1] + beta * V[1]
    assert 179 < denom < 180 and 27000 < db < 28000
    # J37 §2. The column V of the B wall can be replaced by C modulo E.
    cols = [[0] * j + T for j in range(7)] + [C, prod(C, C)]
    cols += [[0] * j + C for j in (4, 2, 1)]
    cols += [[0] + prod(C, C), [0] * 5 + C, [0] * 3 + C]
    mat = arb_mat(
        [[col[i] if i < len(col) else 0 for col in cols] for i in (3, *range(5, 19))]
    )
    assert abs(mat.det()) > 10**6
    assert V[0] > 0 and V[1] > 0
    print(
        "Normal, scaled B difference, reduced determinant:",
        float(denom),
        float(db),
        float(mat.det()),
    )


S = [Q(x, 4) for x in (10, 30, 18, -4, -8, -6, 1, -11, -8, -6, -8, 2, -2, 7, -4)]
R = list(map(Q, (-15, -15, 15, -10, 15, 10, 5, -15, 10, 10, 15, -5, 15)))


def counterexample():
    idx = upstream()
    pt = idx.buildpt(dict(enumerate(S + R, 7)))
    score = idx.total(pt)
    assert score == (0, [-1, 5, 4, 0, -3, 0, -1, -4, -1])
    print("A score at finite center:", score)
    y = [Q(1), Q(0)] + list(reversed(S))
    y = prod(y, y)[:18]
    y[17] += R[-1]
    here = Path(__file__).resolve().parent
    with redirect_stdout(StringIO()):
        bc = run_path(str(here.parent / "J44BC" / "verify-transfer-protection.py"))
    f, s, t, D, _j, J, h, T, Rc, center = bc["solve"](y)
    assert f.degree() == 60 and idx.idx(f, 1) == 6
    assert bc["uny"](D, 6) == fmpq_poly([Q(-25, 12)])
    assert s.gcd(f).degree() == 0
    assert center[0] < 0
    f0 = fmpq_poly([D.to_dict().get((i, 0), Q(0)) for i in range(7)])
    assert f0.degree() == 6 and f0.leading_coefficient() < 0
    assert f0.gcd(f0.derivative()).degree() == idx.idx(f0, 1) == 0
    # The resultant is square-free of full degree. For each simple A,
    # the first subresultant gives B=t(A)/s(A), as in J44BC.
    ctx.prec = 640

    def ev(u, z):
        v = arb(0)
        for c in reversed(u.coeffs()):
            v = v * z + arb(c)
        return v

    def sign(a):
        assert not a.contains(0)
        return 1 if a > 0 else -1

    data = []
    for a, mult in f.complex_roots():
        assert mult == 1
        if not a.imag.contains(0):
            continue
        assert a.imag == 0
        a = a.real
        b = ev(t, a) / ev(s, a)

        def sub(g, a=a, b=b):
            return sum(arb(v) * b**i * a**k for (i, k), v in g.to_dict().items())

        signs = tuple(sign(sub(g)) for g in (h, J, T, Rc))
        data.append((a, sign(a), *signs))
    assert len(data) == 6
    data.sort(key=lambda row: float(row[0]))
    assert all(row[0] < nxt[0] for row, nxt in pairwise(data))
    table = [row[1:] for row in data]
    assert table == [
        (-1, -1, 1, -1, 1),
        (-1, -1, -1, -1, 1),
        (-1, 1, -1, 1, 1),
        (-1, 1, 1, 1, 1),
        (1, -1, 1, 1, 1),
        (1, 1, -1, -1, 1),
    ]
    print("B signs (A,h,J,T,R):", table)
    print("D(0,B) has no real zero; the last two rows alone contribute.")


if __name__ == "__main__":
    limits()
    counterexample()
