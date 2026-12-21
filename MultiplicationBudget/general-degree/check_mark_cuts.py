"""Exact checks on the six-coordinate square test of a pencil.

The examples are polynomial paths in the unrestricted pencils.  They check
local signs and exclusions.  They are not claimed to parametrize all the
pencils of a fixed target of degree 44.
"""

from sympy import QQ, Matrix, Poly, degree, expand, eye, sign, symbols, zeros
from sympy import Rational as Q

s, t = symbols("s t")


def sq(z, k):
    A, B, C, D = z
    u, v, h = k
    return Matrix(
        [
            A * A,
            2 * A * C,
            2 * A * D,
            2 * B * C - u * B**2,
            2 * B * D - v * B**2,
            2 * C * D - h * B**2,
        ]
    )


def functions(y, k):
    p, a, b, c, d, e = y
    u, v, h = k
    J = (a * b - 2 * p * e) / (2 * h)
    delta = v * a - u * b
    n = v * c - u * d
    T = b * c - a * d
    x1 = p * c + u * J
    x2 = p * d + v * J
    return [
        expand(z)
        for z in (
            p,
            a * x2 - b * x1,
            x1**2 + x2**2 - J * (a * a + b * b),
            p * n**2 - T * delta,
        )
    ]


def check_formulas():
    u, v, h, p, r, a, b, c, d, e = symbols("u v h p r a b c d e")
    J = (a * b - 2 * p * e) / (2 * h)
    H = functions([p, a, b, (r * a - u * J) / p, (r * b - v * J) / p, e], (u, v, h))
    assert H[1] == 0
    assert expand(H[2] - (r**2 - J) * (a * a + b * b)) == 0
    assert expand(H[3] * p - (v * a - u * b) ** 2 * (r**2 - J)) == 0
    y = Matrix([p, a, b, c, d, e])
    k = (u, v, h)
    assert all(z == 0 for z in functions(sq([a, b, c, d], k), k)[1:])
    r0 = Matrix([1, *symbols("f i j")])
    P = Matrix(symbols("P0:4"))
    M = Matrix(symbols("M0:6"))
    N = Matrix(symbols("N0:6"))
    # Coefficients of the homogeneous pencil in two affine charts.
    # The first order at infinity is precisely the derivative of the forms.
    L = sq(P + r0, k) - sq(P, k) - sq(r0, k) - 4 * N
    full = functions(y, k)[1:]
    assert [
        expand(z)
        for z in (
            sq(P + t * r0, k)
            - 4 * (M + t * N)
            - sq(r0, k) * t**2
            - L * t
            - sq(P, k)
            + 4 * M
        )
    ] == [0] * 6
    for f, degree0 in zip(full, (3, 4, 3)):
        assert expand(sum(f.diff(j) * j for j in y) - degree0 * f) == 0
    # Local first-mark wall. The crossing determinant below uses X/t
    # because the first mark is kept at t=0.
    B, C, D = symbols("B C D")
    y0 = sq([s, B, C, D], k) + t * y + t * t * sq([1, 0, 0, 0], k)
    p0, X, Y, R = functions(y0, k)
    x = expand(X / t)
    y2 = expand((Y + (1 + t * t) * R) / t)
    assert x.is_polynomial(s, t) and y2.is_polynomial(s, t)
    a0 = {s: 0, t: 0}
    assert x.subs(a0) == 0
    assert expand(y2.subs(a0) - 4 * p * B**2 * (v * C - u * D) ** 2) == 0
    assert (
        expand(
            (p0.diff(s) * x.diff(t) - p0.diff(t) * x.diff(s)).subs(a0)
            - 4 * p**2 * C * D * (v * C - u * D) / h
        )
        == 0
    )
    print("square recovery, Laurent charts and primary p=0 formulas passed")


def inertia(M):
    # Congruence elimination. A purely off-diagonal 2x2 pivot is split.
    out = 0
    while M.rows:
        i = next((i for i in range(M.rows) if M[i, i]), None)
        if i is not None:
            M.row_swap(0, i)
            M.col_swap(0, i)
            out += int(sign(M[0, 0]))
            r = 1
        else:
            pair = next(
                ((i, j) for i in range(M.rows) for j in range(i) if M[i, j]), None
            )
            if pair is None:
                break
            i, j = pair
            for l, m in ((0, j), (1, i)):
                M.row_swap(l, m)
                M.col_swap(l, m)
            r = 2
        M = M[r:, r:] - M[r:, :r] * M[:r, :r].inv() * M[:r, r:]
    return out


def level(vec, locus):
    p, x, y = vec
    p, x, y = (Poly(z.subs(s, locus), t, domain=QQ) for z in (p, x, y))
    assert x.degree() == 4 and x.gcd(x.diff() * p * y).degree() == 0
    C = zeros(4)
    for j in range(4):
        if j < 3:
            C[j + 1, j] = 1
        C[j, 3] = -x.nth(j) / x.LC()

    def trace_count(W):
        R = zeros(4)
        for j in reversed(range(4)):
            R = R * C + W.rem(x).nth(j) * eye(4)
        tr = []
        for _ in range(7):
            tr.append(R.trace())
            R = R * C
        return inertia(Matrix(4, 4, lambda i, j: tr[i + j]))

    g = x.diff() * y
    n = -(trace_count(g) + trace_count(g * p))
    assert n % 2 == 0
    return n // 2


def demo(name, vec, k, end, kind):
    p, X, Y, R = functions(vec, k)
    x = expand(X / t)
    y = expand((Y + (1 + t**2) * R) / t)
    assert x.is_polynomial(s, t) and y.is_polynomial(s, t)
    assert degree(x, t) <= 4 and degree(y, t) <= 6
    point = {s: 0, t: end}
    assert x.subs(point) == 0
    if kind == "true" or kind == "negative":
        assert y.subs(point) == 0
        det = (x.diff(s) * y.diff(t) - x.diff(t) * y.diff(s)).subs(point)
        assert det
        change = 2 * int(sign(det)) if kind == "true" else 0
        assert int(sign(p.subs(point))) == (1 if kind == "true" else -1)
    else:
        assert p.subs(point) == 0
        det = ((p.diff(s) * x.diff(t) - p.diff(t) * x.diff(s)) * y).subs(point)
        assert det
        change = -int(sign(det))
    levels = [level([p, x, y], Q(i, 2**20)) for i in [-1, 1]]
    print(name, levels, "predicted jump", change)
    assert levels[1] - levels[0] == change


def cases():
    k = (2, -1, Q(3))
    r = [1, 3, 2, -2]
    z = [1, -2, 3, 1]
    y = sq(z, k)
    high = sq(r, k)
    for lab, w in [("true", 1), ("negative", -1)]:
        tag = w * sq([1, 2, 1, -3], k) + s * Matrix([0, 0, 0, 0, 0, 1])
        vec = y + t * (tag - y - high) + t**2 * high
        if w == 1:
            p0, X0, _, _ = functions(vec.subs(s, 0), k)
            x0 = Poly(expand(X0 / t), t, domain=QQ)
            assert (
                x0.degree() == 4
                and x0.gcd(x0.diff() * Poly(p0, t, domain=QQ)).degree() == 0
            )
            print("ordinary first-mark quartic, degree 4, simple and coprime to p")
        demo(lab, vec, k, 1, lab)
    for lab, ab in [("axis a", (0, 2)), ("axis b", (3, 0)), ("delta", (2, -1))]:
        tag = Matrix([s, *ab, 3, -4, 1])
        demo(lab, y + t * (tag - y - high) + t**2 * high, k, 1, "boundary")
    # At this primary event a SECOND factorization at the SAME position
    # has squared B-coordinate 1/2. It is not a new product direction.
    assert sq([0, 1, 3, -1], k) == sq([0, 1, 5, -Q(3, 2)], k) / 2
    demo(
        "primary twin",
        sq([s, 1, 3, -1], k) + t * Matrix([2, 3, -4, 1, 7, 1]) + t**2 * high,
        k,
        0,
        "boundary",
    )


if __name__ == "__main__":
    check_formulas()
    cases()
