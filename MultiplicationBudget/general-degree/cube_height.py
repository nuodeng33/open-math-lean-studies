"""Exact rational check for a split-height -2 infinity marking on branch II."""

import sympy as sp
from flint import fmpq as Q
from flint import fmpq_mat
from flint import fmpq_poly as Poly

if not __debug__:
    raise RuntimeError("Enable assertions")


def pol(v):
    return v if isinstance(v, Poly) else Poly([v])


class Dual:
    def __init__(self, a, b=0):
        self.a, self.b = pol(a), pol(b)

    def __add__(self, y):
        y = dual(y)
        return Dual(self.a + y.a, self.b + y.b)

    __radd__ = __add__

    def __neg__(self):
        return Dual(-self.a, -self.b)

    def __sub__(self, y):
        return self + -dual(y)

    def __rsub__(self, y):
        return -self + y

    def __mul__(self, y):
        y = dual(y)
        return Dual(self.a * y.a, self.b * y.a + self.a * y.b)

    __rmul__ = __mul__

    def __pow__(self, n):
        return Dual(self.a**n, n * self.a ** (n - 1) * self.b)

    def __floordiv__(self, y):
        y = dual(y)
        q = self.a // y.a
        return Dual(q, (self.b - q * y.b) // y.a)

    def __mod__(self, y):
        return self - (self // y) * y

    def __truediv__(self, y):
        y = dual(y)
        assert y.a.degree() == 0 and y.b.degree() <= 0
        return self // y

    def __rtruediv__(self, y):
        return dual(y) / self

    def __getitem__(self, i):
        return Dual(self.a[i], self.b[i])

    def __bool__(self):
        return bool(self.a or self.b)

    def __repr__(self):
        return str((self.a, self.b))


def dual(x):
    return x if isinstance(x, Dual) else Dual(x)


X = Dual(Poly([0, 1]))


def res(Y, S):
    return (Y % S)[S.a.degree() - 1]


def chart(data, jj=-1, report=False):
    (
        d,
        e,
        U,
        D,
        h,
        H4,
        H2,
        H1,
        i,
        j,
        mu,
        c,
        z,
        m4,
        m2,
        m1,
        w0,
        w1,
        A8,
        A4,
        A2,
        A1,
        A0,
    ) = [Dual(x, int(k == jj)) for k, x in enumerate(data)]
    u = U + 2 * d
    v5 = D + 2 * e
    w = h + u * e + v5 * d - 2 * d * e
    L = X**4 + d * X**2 + e * X
    H = X**8 + u * X**6 + v5 * X**5 + H4 * X**4 + w * X**3 + H2 * X**2 + H1 * X
    psi = L + U * X**2 + D * X
    r = (D * i + U * j) / h
    A = i * X**2 + j * X
    S = H + r * psi - A + mu
    W = L + c
    M = z * A * psi + m4 * L + m2 * X**2 + m1 * X + z * w0
    Kr = A * psi + w1 * X + w0
    w2 = -res(M * Kr, S) / (z * j)
    Kr += w2 * X**2
    det = U * j - D * i

    def low(B):
        B = B % H
        assert not B[7]
        b1 = (i * B[5] - j * B[6]) / det
        b2 = (U * B[5] - D * B[6]) / det
        b3 = B[3] - e * B[6] - d * B[5] + h * b1
        return b1, b2, b3

    b1, b2, b3 = low((M - z * Kr) * L + z * (W * Kr - H * A + Kr**2 // S))
    C = b3 - r * h * b2 + 2 * z * i * j

    def normal(K):
        x, y, t = low((M * K) % S)
        return x, t - r * h * y

    def f(K):
        a, b = normal(K)
        return a * C - b * b1

    shift = -f(Kr) / (2 * z * i * j * b1)
    Kr += shift * L
    P = S * W + Kr
    v = M - z * Kr
    assert not f(Kr)
    assert not res(P * M, S)
    assert not res(L * Kr, S)
    R = normal(Kr)
    B = low(v * L + z * (W * Kr - H * A + Kr**2 // S))
    assert all(not (left - r1) for left, r1 in zip(B, (b1, b2, b3)))
    J = res(Kr**2, S)
    assert J.a[0] != 0
    Ao = A8 * S + A4 * X**4 + A2 * X**2 + A1 * X + A0
    Z = z * P + v
    F = P**2 + (P * Z) // S + Ao
    G = P * S + Z
    Y = F * G
    assert not res(F, H) and not res(G, H)
    if report:
        assert w2.a[0] == -5 and shift.a[0] == Q(-3925, 96)
        assert tuple(y.a[0] for y in B) == (Q(3, 16), 1, -2)
        assert C.a[0] == -1 and J.a[0] == -12
        assert tuple(y.a[0] for y in R) == (Q(-10965, 512), Q(3655, 32))
        print("w2,shift,b,C,R,J", w2, shift, B, C, R, J)
        print("v,P", v, P)
    return Y.b


def symbolic():
    k1, k2, i, j, h, z, r, l, t, b1, b2, b3 = sp.symbols(
        "U D i j h z r lambda t b1 b2 b3"
    )
    p = sp.Matrix([i, j])
    k = sp.Matrix([k1, k2])
    nu = r * k - p
    y = -b1 * k + b2 * p
    e = -h * b1 + b3
    w = 2 * l * l * nu - 4 * z * p
    yy = 2 * l * (z + l * r) * nu - (z + l * r) ** 2 * k - 4 * y
    ee = 2 * l * l * nu[0] * nu[1] - h * (z + l * r) ** 2 - 4 * e
    s = (w[0] * w[1] - 2 * l * l * ee) / (2 * h)
    B = l * l * yy + s * k
    X = sp.det(sp.Matrix.hstack(w, B))
    c = b3 - r * h * b2 + 2 * i * j * z
    B2 = b2 - z * r
    B3 = b3 + 2 * i * j * z - z * r * r * h
    f = (
        c * l**4
        + r * h * z * z * l**3
        + 2 * z * (B3 + i * j * z) * l**2
        + 4 * i * j * z**3
    )
    sub = {k2: (r * h - k1 * j) / i}
    assert sp.cancel((X - 8 * (k1 * j - k2 * i) * f / h).subs(sub)) == 0
    R1 = b1 - z * t + t * t
    R2 = B2 - z * z / l + (l + 2 * z / l) * t
    R3 = B3 + 2 * z * z * i * j / l**2 + r * h * l * t
    assert sp.cancel(f - l**2 * ((l * l + 2 * z) * R3 - r * h * l * l * R2)) == 0
    Btrial = z + l * r - 2 * t
    v = w / (2 * l)
    assert all(
        sp.cancel(wi) == 0
        for wi in (yy - 2 * Btrial * v + Btrial**2 * k - 4 * (R1 * k - R2 * p))
    )
    assert (
        sp.cancel((ee - 2 * v[0] * v[1] + h * Btrial**2 - 4 * (h * R1 - R3)).subs(sub))
        == 0
    )
    print("symbolic square reduction checked")
    F = sp.Poly(-(l**4) + l**3 + 4, l)
    assert F.count_roots(-sp.oo, sp.oo) == 2
    for lo, hi, sgn in [
        (-sp.Rational(5, 4), -sp.Rational(6, 5), -1),
        (sp.Rational(17, 10), sp.Rational(9, 5), 1),
    ]:
        assert F.count_roots(lo, hi) == 1
        test = sp.Poly(3 * (l * l + 2) ** 2 - 16 * (l * l + 2) + 16, l)
        assert test.count_roots(lo, hi) == 0 and sp.sign(test.eval(lo)) == sgn
        assert sp.sign(F.eval(hi) - F.eval(lo)) == -sgn
    print("height -2 checked")


if __name__ == "__main__":
    symbolic()
    data = [
        0,
        0,
        0,
        1,
        1,
        0,
        0,
        0,
        1,
        1,
        0,
        0,
        1,
        Q(67, 16),
        1,
        6,
        0,
        0,
        1,
        -2,
        3,
        -4,
        5,
    ]
    chart(data, report=True)
    mat = fmpq_mat(
        [[v[i] for i in range(20, 43)] for v in (chart(data, k) for k in range(23))]
    )
    print("rank", mat.rank(), "det", mat.det())

    assert mat.det() == Q(-316217837809033673355, 8192)
