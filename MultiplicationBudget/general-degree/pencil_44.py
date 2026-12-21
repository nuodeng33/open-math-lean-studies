"""Exact checks for the centered 44-degree seven-product reduction.
Uses SymPy only for exact rational functions, polynomial gcd and linear algebra.
"""

from sympy import QQ, Matrix, Poly, expand, sqrt, symbols

X, ell = symbols("X ell")


def poly(v):
    return Poly(v, X, domain=QQ)


def plus(base, coeff):
    return sum((a * b for a, b in zip(base, coeff, strict=True)), poly(0))


def take(f, directions):
    """Remove monic directions in descending order of their distinct degrees."""
    scalars = []
    for b in directions:
        assert b.LC() == 1
        a = f.nth(b.degree())
        f -= b.mul_ground(a)
        scalars.append(a)
    return scalars, f


def example(index, twisted=False):
    # (s6,s5,s4,s3,s2,s1), q2,q1, four input vectors, pencil shift, tails.
    state = index

    def draw():
        nonlocal state
        state = (state * 73 + 17) % 10007
        return state % 13 - 6

    def vec(n):
        return tuple(draw() for _ in range(n))

    u, v, b4, w, b2, b1 = vec(6)
    d, e = vec(2)
    q = poly(X**4 + d * X**2 + e * X)
    s = poly(X**8 + u * X**6 + v * X**5 + b4 * X**4 + w * X**3 + b2 * X**2 + b1 * X)
    H = s * q
    basis = [s, q, poly(X**2), poly(X)]
    W = [H, *basis, poly(1)]
    rows = [vec(4) for _ in range(4)]
    L = [H + plus(basis, row) for row in rows]
    B, C = L[0] * L[1], L[2] * L[3]
    if twisted:
        B = L[0] ** 2 + (L[1] - H) ** 2
        C = L[2] ** 2 + (L[3] - H) ** 2
    diff = C - B
    assert diff.degree() == 20
    G = diff.monic() + plus(W, vec(6))
    r = draw()
    F = B + G.mul_ground(r) + plus(W, vec(6))
    target = F * G + plus(W, vec(6))
    roots = [-r, diff.LC() - r]
    return s, q, F, G, target, roots


def shape(target, u, v, b4, b2, b1):
    d = (target.nth(42) - 4 * u) / 3
    e = (target.nth(41) - 4 * v) / 3
    w = (target.nth(39) - 12 * u * v - 12 * u * e - 12 * v * d - 6 * d * e) / 4
    q = poly(X**4 + d * X**2 + e * X)
    s = poly(X**8 + u * X**6 + v * X**5 + b4 * X**4 + w * X**3 + b2 * X**2 + b1 * X)
    return s, q


def coordinates(s, q):
    # Directions that give W^2 in descending degree.
    return (
        [s * s * q * q, s * s * q, s * s]
        + [s * poly(X**i) for i in range(6, -1, -1)]
        + [poly(X**i) for i in range(6, -1, -1)]
    )


def recover(target, args):
    """Only 11 scalar entries are provided in addition to the target."""
    u, v, b4, b2, b1, c, a4, a2, a1, a0, t6 = args
    s, q = shape(target, u, v, b4, b2, b1)
    directions = coordinates(s, q)
    G = (
        s * s * (q + poly(c))
        + s * poly(a4 * X**4 + a2 * X**2 + a1 * X + a0)
        + poly(t6 * X**6)
    )
    # Coefficients of A at 6, 5 and 3 enter the missing quotient
    # coefficients at 18, 17 and 15 respectively, all with slope -1.
    for j in (6, 5, 3):
        F = target.quo(G)
        delta = take(F, directions)[1].nth(12 + j)
        G += s * poly(X**j).mul_ground(delta)

    def errors(g):
        f, r = target.div(g)
        hole = take(f, directions)[1]
        return Matrix([hole.nth(7)] + [r.nth(i) for i in range(19, 14, -1)])

    err = errors(G)
    mat = Matrix.hstack(*[errors(G + poly(X**i)) - err for i in range(6)])
    assert mat.det() != 0
    # The neglected low coefficients enter these six tests affinely.
    tail = mat.inv() * (-err)
    G += plus([poly(X**i) for i in range(6)], tail)
    F, R = target.div(G)
    assert errors(G).is_zero_matrix
    assert take(F, directions)[1].is_zero
    W = [s * q, s, q, poly(X**2), poly(X), poly(1)]
    _, left = take(R, W)
    assert left.degree() <= 14
    return s, q, F, G, left, mat.det()


def square_data(s, q, F, G):
    # s, q are monic of degrees 8 and 4 with zero next coefficient.
    u, v, w = (s.nth(i) for i in (6, 5, 3))
    d, e = q.nth(2), q.nth(1)
    U, V = u - 2 * d, v - 2 * e
    W = w - 2 * d * e - U * e - V * d
    assert W != 0
    x, x2 = poly(X), poly(X**2)
    H = s * q
    T = [s, q, x2, x]
    six = [s * s, s * x2, s * x, q * x2, q * x, poly(X**3)]
    basis = [H, *T, poly(1)]
    enlarged = [H * el for el in T] + six + basis
    assert Matrix([[f.nth(j) for f in enlarged] for j in range(21)]).rank() == 16

    def complete(g):
        mat = Matrix([[f.nth(j) for f in enlarged] for j in range(21)])
        z = mat.gauss_jordan_solve(Matrix([g.nth(j) for j in range(21)]))[0]
        A, M = plus(T, z[:4]), plus(six, z[4:10])
        b = A * A - M.mul_ground(4)
        Y = Matrix([[f.nth(j) for f in six + basis] for j in range(17)])
        return A, Y.gauss_jordan_solve(Matrix([b.nth(j) for j in range(17)]))[0][:6]

    y0, y1, y2 = [complete(F - H * H + G.mul_ground(k))[1] for k in (0, 1, -1)]
    coeffs = [
        a + (b - c) * ell / 2 + ((b + c) / 2 - a) * ell**2
        for a, b, c in zip(y0, y1, y2, strict=True)
    ]
    p, a, b, c, d, e = [expand(v0) for v0 in coeffs]
    assert expand(p).coeff(ell, 2) == 1
    gap = V * a - U * b
    num = V * c - U * d
    quad = b * c - a * d
    r1 = Poly(p * num * num - quad * gap, ell, domain=QQ)
    r2 = Poly((2 * p * e - a * b) * gap + 2 * W * p * quad, ell, domain=QQ)

    def certificate(value):
        assert gap.subs(ell, value) != 0
        sp0, sa, sb, sc, sd, _se = [
            expr.subs(ell, value) for expr in (p, a, b, c, d, e)
        ]
        if sp0 < 0:
            return False
        assert sp0 > 0
        A = sqrt(sp0)
        B = A * (V * sc - U * sd) / (V * sa - U * sb)
        Z = plus(T, [A, B, sa / (2 * A), sb / (2 * A)])
        pencil = F + G.mul_ground(value)
        M, _ = complete(pencil - H * H)
        rebuilt = (H + (M + Z).mul_ground(QQ(1, 2))) * (
            H + (M - Z).mul_ground(QQ(1, 2))
        )
        assert take(pencil - rebuilt, basis)[1].is_zero
        return True

    return p, gap, r1, r2, W, certificate


def check(index, twisted=False):
    s, q, F, G, target, roots = example(index, twisted)
    u, v, b4, _w, b2, b1 = [s.nth(i) for i in (6, 5, 4, 3, 2, 1)]
    assert target.degree() == 44 and target.nth(43) == 0
    g, zero = take(G, coordinates(s, q))
    assert zero.is_zero
    args = (u, v, b4, b2, b1, g[2], g[5], g[7], g[8], g[9], g[10])
    s1, q1, F1, G1, left, determinant = recover(target, args)
    assert (s, q, F, G) == (s1, q1, F1, G1)
    assert left.is_zero
    p, gap, r1, r2, W, certificate = square_data(s, q, F, G)
    for value in roots:
        assert p.subs(ell, value) != 0 and gap.subs(ell, value) != 0
        assert certificate(value) == (not twisted)
        assert r1.eval(value) == 0 and r2.eval(value) == 0
    assert r1.gcd(r2).monic() == Poly(
        (ell - roots[0]) * (ell - roots[1]), ell, domain=QQ
    )
    assert r1.degree() == r2.degree() == 5
    base = [r1.as_expr(), r2.as_expr()]
    T = Matrix.hstack(
        *[
            Matrix([Poly(f * ell**j, ell, domain=QQ).nth(i) for i in range(10)])
            for f in base
            for j in range(5)
        ]
    )
    assert T.rank() == 8
    assert len(set(roots)) == 2
    print(
        "seed",
        index,
        "conjugate" if twisted else "real",
        "square signs",
        [p.subs(ell, t) for t in roots],
        "W",
        W,
        "det",
        determinant,
        "roots",
        roots,
        "pencil degrees",
        r1.degree(),
        r2.degree(),
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    check(11)
    check(11, True)
