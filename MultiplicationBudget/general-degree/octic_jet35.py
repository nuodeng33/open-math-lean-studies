"""A simultaneous first-derivative certificate on the C to history-35 family.
Run Python with SymPy and assertions enabled.
"""

import sympy as s

if not __debug__:
    raise RuntimeError("enable assertions")

X, z = s.symbols("X z")
L = X**4 + X**2 - X
H = X**8 + X**6 + 2 * X**5 - X**3 + X**2
T = H * L
S = H + 2 * L + 3 * X**2 + X + 2
e4 = [X**4, X**2, X]
e8 = [H, *e4]
e12 = [T, *e8]
b = [-2, 0, 1, -1]
q = [1, 3, 1]


def comb(cs, vs):
    return sum(c * v for c, v in zip(cs, vs))


def matrix(ps, lo=11):
    return s.Matrix(
        [
            [f.nth(i) for i in range(lo + 27, lo - 1, -1)]
            for f in [s.Poly(poly, X) for poly in ps]
        ]
    ).T


def columns(a, p):
    U = T + comb(a, e8)
    V = T + comb(b, e8)
    A = U * V
    P = comb(p, e12)
    Q = comb(q, [T, H, X**4])
    Z = S * (A + P) + Q
    dS, dZ = [], []

    def record(t, y):
        dS.append(t)
        dZ.append(y)

    for h, l in [(X**i, 0) for i in (6, 5, 4, 3, 2, 1)] + [(0, X**2), (0, X)]:
        y = h * L + H * l
        dA = (y + a[0] * h) * V + U * (y + b[0] * h)
        record(h, h * (A + P) + S * (dA + p[0] * y + p[1] * h) + q[0] * y + q[1] * h)
    for factor in (V, U):
        for v in e8:
            record(0, S * factor * v)
    for v in [*e4, 1]:
        record(v, v * (A + P))
    for v in e12:
        record(0, S * v)
    for v in [T, H, X**4]:
        record(0, v)
    assert len(dS) == len(dZ) == 28
    J0 = matrix([S * t for t in dZ])
    J1 = matrix([Z * t for t in dS])
    assert J1.rank() == 7
    return J0, J1


def minors(a, p):
    J0, J1 = columns(a, p)
    tests = matrix([S * X**5, S * (X**6 + 3 * X**3), S * X**6, S * X**3])
    rows = [[], [], [], [], []]
    for i in range(8):
        J = J0 - i * J1
        rows[0].append(J.det(method="domain-ge"))
        K = J.copy()
        K[:, 0] = tests[:, 0]
        rows[1].append(K.det(method="domain-ge"))
        K = J.copy()
        K[:, 1] = tests[:, 1]
        rows[2].append(K.det(method="domain-ge"))
        K = J.copy()
        K[:, :2] = tests[:, 2:]
        rows[3].append(K.det(method="domain-ge"))
        K = J.copy()
        K[:, 0] = tests[:, 3]
        rows[4].append(K.det(method="domain-ge"))
    return [s.Poly(s.interpolate(list(enumerate(r)), z), z) for r in rows]


R = s.Poly(s.rem(T, S, X), X)
assert [R.nth(i) for i in [6, 5, 3]] == [-5, 7, 4]
assert s.Poly(s.rem(L * R.as_expr(), S, X), X).nth(7) == 19
first = minors([1, 1, 1, 0], [2, -1, 0, 1, -1])
second = minors([2, -1, 1, 0], [1, 3, 2, -1, 1])
for f, g, m in zip(first, second, [2, 3, 3, 4, 3]):
    h = f.gcd(g).monic()
    assert h.as_expr().expand() == ((z - 3) * (z - 1) ** m).expand()
    assert f.count_roots(0, s.Rational(1, 2)) == 0
    assert f.eval(s.Rational(1, 3)) != 0

    print("First sample", s.factor(f.as_expr()))
    print("Second sample", s.factor(g.as_expr()))
    print("Monic gcd", s.factor(h.as_expr()))
    print("First sample zeros in [0,1/2]", f.count_roots(0, s.Rational(1, 2)))

J0, J1 = columns([1, 1, 1, 0], [2, -1, 0, 1, -1])
for a, delcols, delrows in [(1, [25, 27], [19, 23]), (3, [27], [3])]:
    K = (J0 - a * J1)[
        [i for i in range(28) if i not in delrows],
        [i for i in range(28) if i not in delcols],
    ]
    det = K.det(method="domain-ge")
    assert det != 0
    print("Weight", a, "minor size", K.rows, "determinant", det)
