"""Independent rational audit of the fixed fifth-product example.

Uses python-flint, no imports from the project. The reversal recurrence
is obtained from C P+b C²=Y, with no Catalan truncation.
"""

from flint import fmpq
from flint import fmpq_mat as mat
from flint import fmpq_poly as poly

if not __debug__:
    raise RuntimeError("enable assertions")
X = poly([0, 1])
I = X**0
Q = fmpq
state = 1


def sample():
    global state
    state = (state * 73 + 17) % 10007
    return state % 13 - 6


def comb(base, coeff=None):
    if coeff is None:
        coeff = [sample() for f in base]
    return sum((f * a for f, a in zip(base, coeff, strict=True)), poly([]))


def reduce(f, V):
    for g in V:
        f = f - g * f[g.degree()]
    return f


def res(f, g):
    return (f % g)[g.degree() - 1] / g.leading_coefficient()


H = X**8 + comb([X**i for i in [6, 5, 4, 3, 2, 1]])
L = X**4 + comb([X**2, X])
T = H * L
E = [H, L, X**2, X]
V = [T, *E, I]
U = H[6] - 2 * L[2]
D = H[5] - 2 * L[1]
h = res(H, L)
f1, f2, f3, f4 = [T + comb(E) for _ in range(4)]
A0, A1 = f1 * f2, f3 * f4
G = (A1 - A0) / (A1 - A0)[20] + comb(V)
b0 = sample()
F = A0 + b0 * G + comb(V)
Y = F * G + comb(V)
P = reduce(A0, V)
assert b0 == -3
assert (h, res(Y, H * P), res(Y**2, H * P**3), res(Y**3, H * P**5)) == (-4, 36, 12, -4)


def at(a, j):
    return a[j] if j >= 0 else Q(0)


def series(Y, b):
    n = 29
    c = []
    r = []
    for i in range(n + 1):
        c.append(
            Y[44 - i]
            - sum(P[24 - j] * c[i - j] for j in range(1, min(i, 24) + 1))
            - b * sum(c[j] * c[i - 4 - j] for j in range(i - 3))
        )
        r.append(
            c[i]
            - sum(
                (at(P, 24 - j) + 2 * b * at(c, j - 4)) * r[i - j]
                for j in range(1, i + 1)
            )
        )
    C = poly(c[:21][::-1])
    M = mat(
        [
            [sum(f[j] * at(r, i + j - 4) for j in range(f.degree() + 1)) for f in V]
            for i in range(1, 8)
        ]
    )
    M6 = mat([[M[i, j] for j in range(6)] for i in range(6)])
    u = M6.inv() * mat([[c[i + 20]] for i in range(1, 7)])
    left = c[27] - (M * u)[6, 0]
    u0 = comb(V, [u[i, 0] for i in range(6)])
    R16 = poly(r[:17][::-1])
    gp = C - (u0 * R16) // X**20
    fp = P + b * gp + u0 + I * u[0, 0] ** 2
    # Independent determinant identity.
    w = P + 2 * b * C
    j2 = (w * X**2 // C)[0]
    u1 = (T * C // w) - res(T * C, w) * (H * C // w) / h
    j = res(w * u1, C)
    assert M6.det() == -h * j * j2
    assert (Y - fp * gp).degree() <= 17 and (Y - fp * gp)[17] == left
    return C, fp, gp, left, M6.det(), u, j


def pencil(C):
    base = [
        T * T,
        *[T * e for e in E],
        H * H,
        H * X**2,
        H * X,
        L * X**2,
        L * X,
        X**3,
        *V,
    ]
    rows = [*range(7), *range(8, 15), 16, 20, 24]
    A = mat([[f[j] for f in base] for j in rows]).inv()

    def coefficients(f):
        c = A * mat([[f[j]] for j in rows])
        z = [c[j, 0] for j in range(len(rows))]
        assert comb(base, z) == f
        return z

    y = coefficients(P)
    z = coefficients(C)
    r, r2, r3 = z[2:5]
    direct = mat(
        [
            [1, 0, 0, 0],
            [r2, 0, 1, 0],
            [r3, 0, 0, 1],
            [0, r2 - U * r, r, 0],
            [0, r3 - D * r, 0, r],
            [0, -h * r, r3, r2],
        ]
    )
    aug = mat([[direct[i, j] for j in range(4)] + [z[5 + i]] for i in range(6)])
    assert (direct.rank(), aug.rank()) == (4, 5)
    print("direct 12x8 ranks", direct.rank(), aug.rank())
    # X in the following quadratics denotes the pencil parameter.
    a, b, c, d, m, n, o, p, q, r = [I * y[i] + X * z[i] for i in range(1, 11)]
    square = a * a - 4 * m
    x1, x2 = 2 * a * c - 4 * n, 2 * a * d - 4 * o
    x3, x4 = 2 * b * c - U * b * b - 4 * p, 2 * b * d - D * b * b - 4 * q
    x5 = 2 * c * d - h * b * b - 4 * r
    de = D * x1 - U * x2
    nu = D * x3 - U * x4
    u = x2 * x3 - x1 * x4
    eq1 = square * nu**2 - u * de
    eq2 = (2 * square * x5 - x1 * x2) * de + 2 * h * square * u
    assert eq1.degree() == eq2.degree() == 5
    return eq1.gcd(eq2), square[0], z[5] - y[1] / 2


for b in (Q(-3), Q(3, 2)):
    C, f, g, r7, det, v, j = series(Y, b)
    common, p1, other = pencil(C)
    assert b + other == Q(-3, 2) and j == h * (other**2 - p1 / 4)
    print("b", b, "other", other, "gcd", common, "det", det, "slot7", r7)
    if b == -3:
        assert common == X * (X - 6 * I)
        assert f == F and g == G and not r7 and det == Q(-848, 3)
        assert v[0, 0] == 675 and v[5, 0] + v[0, 0] ** 2 == 6
    else:
        assert common == X and det == Q(-3710, 3) and r7 == Q(-74116428277, 534240)

# Reconstruct the entire affine map of the nine middle rows from the basis.
# Identically verify all homogeneous cubic terms disappear under old readout.
b = Q(-3)


def coords(Y):
    _, f, g, _, _, v, _ = series(Y, b)
    return g, f - v[0, 0] ** 2 * I, v[0, 0]


g0, f0, x0 = coords(Y)
basis = []
for i in range(18, 27):
    g, f, x = coords(Y + X**i)
    assert reduce(g - g0, V).is_zero()
    basis.append((g - g0, f - f0, x - x0))
for g, _, _ in basis:
    assert reduce(g, V).is_zero()
# For each pair, check the complete polynomial coefficient of the second
# difference against the predicted quadratic form before old readout.
Hess = {}
aP = (P - T * T)[20]
for i, (gi, fi, xi) in enumerate(basis):
    for j, (gj, fj, xj) in enumerate(basis[: i + 1]):

        def last(W):
            _, f, g, *_ = series(W, b)
            return reduce(f * g, V)

        di, dj = X ** (18 + i), X ** (18 + j)
        second = last(Y + di + dj) - last(Y + di) - last(Y + dj) + last(Y)
        predicted = reduce(fi * gj + fj * gi + 2 * xi * xj * g0, V)
        assert second == predicted
        yi = (fi - b * gi - xi * T)[8]
        yj = (fj - b * gj - xj * T)[8]
        assert second[16] == 2 * (aP + 3 * b) * xi * xj - 2 * (xi * yj + xj * yi)
        assert not second[17] and not second[15] and not res(second, H)
        Hess[i, j] = Hess[j, i] = [second[k] for k in range(18)]
print("PASS all 45 mixed and diagonal Hessian coefficients")


image = mat([Hess[i, j] for i in range(9) for j in range(i + 1)])
kernel = mat([[entry for j in range(9) for entry in Hess[i, j]] for i in range(9)])
assert image.rank() == 9 and 9 - kernel.rank() == 2
print("PASS rank", image.rank(), "and common radical", 9 - kernel.rank())
