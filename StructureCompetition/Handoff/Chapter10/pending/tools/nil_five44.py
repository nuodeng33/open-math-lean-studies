"""Five distinct real marks for a single rational cubic-layer target."""

from itertools import combinations

from flint import fmpq as Q
from flint import fmpq_mat as Matrix
from flint import fmpq_poly as Poly
from flint import nmod_poly

t = Poly([0, 1])
t11 = t**11
a, b, c, d = map(Q, (-1, 1, 0, -1))
A, C = Q(31, 100), Q(-2, 5)
h = Q(-1, 3)
G = t**5 + a * t**4 + b * t**3 + c * t * t + d * t
G -= (t11 % G)[4] / (2 * b - 3 * a * a)
F, R = divmod(t11, G)
assert R.degree() <= 3
r, s = R[3], R[2]


def lower():
    cols = [G * t**i for i in range(6)] + [F * t**i for i in range(4)] + [r * t]
    X = Matrix(
        [[g[i] for g in cols] for i in range(1, 11)]
        + [[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -2]]
    )

    def solve(rhs, last, lead):
        solution = X.solve(
            Matrix(11, 1, [rhs[i] for i in range(1, 11)] + [last])
        ).entries()
        return Poly(solution[:6]), Poly(solution[6:10]) + lead, solution[10]

    lead = 2 * t**4 / 3
    F1, G1, j = solve(-lead * F - r * h * t * t - s * t, -2 * a / 3, lead)
    F2, G2, m = solve(-F1 * G1, h * h, 0)
    assert (G * F1 + F * G1 + r * (h * t * t + j * t) + s * t).degree() <= 0
    assert (G * F2 + F * G2 + F1 * G1 + r * m * t).degree() <= 0
    return F1, G1, j, F2, G2, m


F1, G1, j, F2, G2, m = lower()
u = t
P = A * u + C
B = 2 * a * a - b - P + a * u
D = u * u - 4 * P


def pure(i):
    return F[i] + (a + u) * G[i]


def top(i):
    return F1[i] + (a + u) * G1[i]


def sec(i):
    return F2[i] + (a + u) * G2[i]


def raw(y):
    J = (u * B - y * D) / 2
    K = (B * B - y * y * D) / 4
    ph3 = pure(3) - J
    ph2 = pure(2) - K
    c0 = top(3) - h * B - j * u - 2 * P
    c1 = top(2) - j * B - J - h * ph3
    c2 = top(1) - j * ph3 - ph2
    d0 = sec(3) - u * m - h * (2 * j + u)
    d1 = sec(2) - B * m - h * c0 - j * j - j * u - P
    d2 = sec(1) - j * c0 - c1 - m * ph3
    f = c2 - (B - y * u) * c0 / 2 - y * c1
    q = d2 - (B - y * u) * d0 / 2 - y * d1
    return f, q, ph3, ph2, c0, c1, d0, d1, J


f0, q0, *_ = raw(a - A)
f1, q1, *_ = raw(a - A + 1)
f2 = -11 * D / 12
f1 -= f0 + f2
q1 -= q0
p = f0 * q1**2 - f1 * q1 * q0 + f2 * q0**2
assert p.degree() == 5
p = p / p[5]


def inv(t):
    g, z, _ = t.xgcd(p)
    assert g == 1
    return z


y = (a - A - q0 * inv(q1)) % p
f, q, phi3, phi2, c0, c1, d0, d1, J = raw(y)
assert f % p == q % p == 0
Z = (u * c0 - 2 * c1) * inv(D) % p
Zp = (u * d0 - 2 * d1) * inv(D) % p
Ralpha = (c0 * d0 - D * Z * Zp) / 2 % p
Rlam = (7 * phi2 / 3 + (c0 * c0 - D * Z * Z) / 2) % p
Rell = phi3 % p
mat = Matrix(
    [[col[i] for col in (Poly([1]), u, -Ralpha, -Rlam, -Rell)] for i in range(5)]
)
L0, L1, alpha, lam, ell = mat.solve(
    Matrix(5, 1, [(phi2 % p)[i] for i in range(5)])
).entries()
assert alpha and 1 + 77 * lam / 9
g = 1 + 7 * lam / 3
tg = 1 - lam / 3
base = (phi2 + Ralpha * alpha + Rlam * lam + Rell * ell) % p
assert base == L0 + L1 * u
V = [
    base,
    B * ell
    + J * g
    + phi3 * tg
    + alpha * (c0 * m + d0 * j + d1)
    + 2 * lam * (c0 * j + c1),
    u * ell
    + 2 * P * g
    + B * tg
    + alpha * (2 * j * m + u * m + d0 * h)
    + 2 * lam * (j * j + u * j + P + c0 * h),
    2 * ell + u * (tg + g) + 2 * alpha * h * m + 2 * lam * h * (2 * j + u),
    Poly([2 * tg + 2 * lam * h * h]),
]
assert all(poly.degree() <= 1 for poly in V)
G3 = Poly([poly[1] for poly in V])
F3 = Poly([poly[0] for poly in V]) - a * G3
W = (
    F * G3
    + G * F3
    + alpha * (F1 * G2 + F2 * G1)
    + 2 * lam * F1 * G1
    + r * (tg * t + ell)
    + s * g
)
assert W.degree() == 9 and W[9] == 4


def field(v, prime):
    if isinstance(v, Poly):
        return nmod_poly([field(a, prime) for a in v.coeffs()], prime)
    return (int(v.numerator) * pow(int(v.denominator), -1, prime)) % prime


def upper():
    cols = [t**i * G for i in range(5)] + [t**i * F for i in range(4)]
    cols += [F1 * G2 + F2 * G1, 2 * F1 * G1 - r * t / 3 + 7 * s / 3, Poly([r])]
    M = Matrix(
        [[z[i] for z in cols] for i in range(10)]
        + [
            [0] * 8 + [1, 0, Q(-4, 3), 0],
            [0, 0, 0, 1, 0, 0, 0, 0, a, 2 * m / 3, 4 * j / 3, -2],
        ]
    )
    return M.det()


def rational():
    assert all(p(a) * p(b) < 0 for a, b in [(-7, -6), (-5, -4), (0, 1), (1, 2), (3, 4)])
    assert A * A + C < 0 and mat.det() and upper()
    assert alpha > 0 and 1 + 77 * lam / 9 > 0
    assert 2 * b - 3 * a * a
    print("pure G", G)
    print("pure F", F)
    print("positions", p)
    print("five-row determinant", mat.det())
    print("upper determinant", upper())
    print("alpha, lambda, ell", alpha, lam, ell)
    print("constant cubic interpolant", L0, L1)
    print("target", W)


PR = 1583


def field0(x):
    return field(x, PR)


def at(poly, R):
    return int(field0(poly)(R))


def source():
    k = pow(field0(alpha), pow(3, -1, PR - 1), PR)
    n = field0(lam) * pow(k, -1, PR) % PR
    assert k**3 % PR == field0(alpha)
    return [
        int(v) % PR
        for v in (
            k,
            k * field0(h),
            k * field0(j),
            n,
            n * field0(h),
            n * field0(j) + k * k * field0(m),
            field0(g),
            field0(ell),
            field0(a),
            field0(r),
            field0(s),
        )
    ]


def get_mark(root, k, n):
    M1 = k * at(c0, root) % PR
    K1 = k * at(Z, root) % PR
    M2 = (n * at(c0, root) + k * k * at(d0, root)) % PR
    K2 = (n * at(Z, root) + k * k * at(Zp, root)) % PR
    phU = k * at(top(0), root)
    phU2 = (
        n * at(top(0), root)
        + k * k * at(sec(0), root)
        - pow(4, -1, PR) * (M1 * M1 - at(D, root) * K1 * K1)
    )
    return [
        int(v) % PR
        for v in (
            root,
            at(P, root),
            at(B, root),
            at(y, root),
            M1,
            K1,
            M2,
            K2,
            at(phi3, root),
            at(phi2, root),
            at(pure(1), root),
            at(pure(0), root),
            phU,
            phU2,
        )
    ]


def evaluate(x):
    k, h1, j1, n, i1, v1, g1, l, a, r, s = x[:11]
    H = [0] * 9
    H[8] = 1
    H[5] = k
    H[6] = n
    H[3] = g1
    T = [0] * 13
    T[12] = 1
    T[9] = h1
    T[5] = j1
    T[10] = i1
    T[6] = v1
    T[7] = (g1 + n * h1 + k * i1 - 2 * k * n) % PR
    T[3] = l

    def prod(f, g):
        out = [0] * (len(f) + len(g) - 1)
        for i, coef in enumerate(f):
            if not coef:
                continue
            for j, val in enumerate(g):
                if i % 4 + j % 4 < 4:
                    out[i + j] += coef * val
        return [a % PR for a in out]

    def linear(m, *pairs):
        out = [0] * m
        for coef, poly in pairs:
            for i, val in enumerate(poly):
                out[i] += coef * val
        return [a % PR for a in out]

    def arm(z):
        u, P, B, L, m1, k1, m2, k2, p3, p2, p1, p0, pU, pU2 = z
        disc = (u * u - 4 * P) % PR
        l = linear(13, (2, T), (u, H), (1, [0, m1, m2, 0, B]))
        n = linear(9, (1, H), (1, [0, k1, k2, 0, L]))
        return linear(
            25,
            (1, prod(l, l)),
            (-disc, prod(n, n)),
            (4 * p3, T),
            (4 * p2, H),
            (4, [p0, pU, pU2, 0, p1]),
        )

    f1, f2 = arm(x[11:25]), arm(x[25:])
    den = x[11] - x[25]
    # Both products still carry the factor 4.
    G = linear(25, (1, f1), (-1, f2))
    F = linear(25, (den, f1), (-a - x[11], G))
    assert G[24] == 0 and not any(G[21:])
    y = linear(
        45,
        (1, prod(F, G[:21])),
        (16 * den**2 * r, T),
        (16 * den**2 * s, H),
        (-16 * den**2, [field0(W[j // 4]) if j % 4 == 3 else 0 for j in range(43)]),
    )
    assert y[44] == 16 * den**2 % PR and not y[43]
    return [y[i] for i in range(3, 43) if i != 4]


def det(A):
    sign = 1
    for i in range(len(A)):
        l = next(k for k in range(i, len(A)) if A[k][i])
        if l != i:
            A[l], A[i] = A[i], A[l]
            sign = -sign
        sign = sign * A[i][i] % PR
        for j in range(i + 1, len(A)):
            val = A[j][i] * pow(A[i][i], -1, PR) % PR
            A[j] = [(v - val * w) % PR for v, w in zip(A[j], A[i], strict=True)]
    return sign


def jac(x):
    out = []
    assert evaluate(x) == [0] * 39
    for i in range(len(x)):
        vals = []
        for k in (1, 2, 3, 4, 5):
            z = x.copy()
            z[i] = (z[i] + k) % PR
            vals.append(evaluate(z))
        # 60 times the derivative for degree at most five at zero.
        out.append(
            [
                sum(v * c for v, c in zip(row, (300, -300, 200, -75, 12), strict=True))
                * pow(60, -1, PR)
                % PR
                for row in zip(*vals, strict=True)
            ]
        )
    return det(out)


def replay():
    if not __debug__:
        raise RuntimeError("enable assertions")
    rational()
    assert all(PR % i for i in range(2, 41))
    base = source()
    k, n = base[0], base[3]
    roots = sorted(int(t) for t, m in field0(p).roots())
    print("prime", PR, "roots", roots, "k,n", k, n)
    assert roots == [783, 801, 831, 884, 1476] and (k, n) == (305, 914)
    assert field0(1 + 77 * lam / 9) and field0(alpha)
    assert len(roots) == 5 and all(at(q1, R) and at(D, R) for R in roots)
    marks = [get_mark(R, k, n) for R in roots]
    jacobians = [jac(base + marks[i] + marks[j]) for i, j in combinations(range(5), 2)]
    print("determinants in lexicographic order", jacobians)
    assert jacobians == [88, 93, 235, 763, 620, 287, 784, 54, 364, 600]
    print("PASS")


if __name__ == "__main__":
    replay()
