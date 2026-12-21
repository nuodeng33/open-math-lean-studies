"""Exact construction and checks for HIGH-PAIR-44 with SymPy."""

from sympy import QQ, Matrix, Poly, Symbol, interpolate
from sympy import Rational as rat

from pencil_44 import X, coordinates, plus, poly, shape, take


def neg(f, g, i=1):
    return (f * poly(X**i)).quo(g).nth(0)


def gap(f, U):
    return take(f, U)[1]


class Head:
    """Y is centered monic. beta is the direct H**2 coefficient of G."""

    def __init__(self, Y, u, v, b4, b2, b1, beta):
        self.Y = Y
        H, L = shape(Y, u, v, b4, b2, b1)
        T = H * L
        x, x2, x3, x4 = [poly(X**i) for i in range(1, 5)]
        d, e = L.nth(2), L.nth(1)
        U, V = u - 2 * d, v - 2 * e
        h = neg(H, L)
        assert h
        self.UV = [U, V]
        self.T, self.H, self.L, self.h = T, H, L, h
        self.upper = [H, L, x2, x]
        self.six = [H**2, H * x2, H * x, L * x2, L * x, x3]
        self.old = [T, *self.upper, poly(1)]
        self.cols = (
            [T**2] + [T * p for p in self.upper] + self.six + self.old + [x3 * x4]
        )
        self.rows = [24, 20, 16, *range(14, -1, -1)]
        self.inv = Matrix([[f.nth(i) for f in self.cols] for i in self.rows]).inv()
        G = H**2 * (L + poly(beta))
        for i in (6, 5, 3):
            corr = gap(Y.quo(G), coordinates(H, L)).nth(12 + i)
            G += H * poly(X**i).mul_ground(corr)
        C = self.split(G)
        self.R = C[1:5]
        assert self.R[0] == 1
        self.n1 = C[5]
        assert self.R[1] + self.n1 == beta
        self.ghead = T * plus(self.upper, self.R) + self.six[0].mul_ground(self.n1)
        F = Y.quo(G)
        C = self.split(F)
        self.a, self.m1 = C[1], C[5]
        self.c = self.a - beta
        self.delta = self.a**2 - 4 * self.m1 - (self.a - 2 * self.n1) ** 2
        assert self.n1 == neg(G, T) / h and self.m1 == neg(F, T) / h
        p, q, r = [neg(Y, G**2, i) for i in (2, 3, 5)]
        self.p, self.q = p, q
        self.k4 = neg(Y * H**2, G**3, 4)
        B = (r + (v - e) * p + (u - d) * q) / h
        self.Q0 = H + poly(B * X**4 + ((u - d) * B - p) * X**2 + ((v - e) * B - q) * X)
        assert gap((self.Q0 * Y).quo(G**2), self.old).is_zero
        self.j = neg(Y * self.Q0, G**2)
        assert self.j == neg(Y * H, G**2) + h * B**2 - 2 * p * q
        self.L2 = 2 * p - self.R[2] + U * self.R[1]
        self.L3 = 2 * q - self.R[3] + V * self.R[1]
        self.low = [x4, x2, x]
        self.Jinv = Matrix.hstack(
            *(Matrix(self.split(-L * g)[8:11]) for g in self.low)
        ).inv()

    def split(self, f):
        coords = self.inv * Matrix([f.nth(i) for i in self.rows])
        assert plus(self.cols, coords) == f
        return list(coords)

    def secant(self, s1, s2):
        # Nonzero s_i and nonsquare leading conic for these examples.
        assert self.delta
        c0 = self.a - 2 * self.n1
        positions = [
            ((s - self.delta / s) / 2 - c0, (s + self.delta / s) / 2)
            for s in (rat(s1), rat(s2))
        ]
        (l, A), (l1, A1) = positions
        assert A * A1 * (l1 - l) * (A1 - A)
        sig = -3 * (l1 - l) / (A1 - A)
        om = (sig * A - (2 * self.c - self.a - 3 * l)) / 2
        rho = (2 * om + self.R[1]) / 3
        return positions, sig, om, rho

    def section(self, t, s1, s2, ratios=None):
        positions, sig, om, rho = self.secant(s1, s2)
        if ratios is None:
            ratios = (rho, rho)
        (l0, _A0), (l1, _A1) = positions
        r, r2, r3 = self.R[1:]
        base = self.ghead + self.T.mul_ground(t)
        F0 = self.Y.quo(base)
        head = self.split(F0)
        b = head[2]
        assert self.m1 == head[5]

        def complete(x2, x3, build=False):
            xs = [x2, x3]
            ys = []
            Cs = [[], []]
            ms = []
            for j, x in enumerate(xs):
                p0, m0, rj, Uj = head[3 + j], head[6 + j], self.R[2 + j], self.UV[j]

                def data(i, y, p0=p0, m0=m0, rj=rj, x=x, Uj=Uj):
                    l, A = positions[i]
                    B = A * ratios[i]
                    bi = b + l * r
                    dj = p0 + l * rj - x
                    C = (
                        (self.a + l) * (p0 + l * rj)
                        - 2 * m0
                        + (2 * self.c - self.a - 3 * l) * x
                        + 2 * y
                    ) / A
                    M = (2 * bi * dj - Uj * bi**2 - 2 * B * C + Uj * B**2) / 4 - l * y
                    return C, M

                diff = data(1, 0)[1] - data(0, 0)[1]
                y = diff / (l1 - l0 + ratios[1] - ratios[0])
                ys.append(y)
                for i in range(2):
                    C, M = data(i, y)
                    Cs[i].append(C)
                    if i == 0:
                        ms.append(M)
                    else:
                        assert ms[-1] == M
            G = base + plus(self.six[1:5], xs + ys)
            n6 = self.split(self.Y.quo(G))[-1]
            G += poly(X**3).mul_ground(n6)
            n6values = []
            for i, (l, A) in enumerate(positions):
                B = A * ratios[i]
                C2, C3 = Cs[i]
                m6 = (
                    2 * (head[3] + l * r2 - x2) * (head[4] + l * r3 - x3)
                    - self.h * (b + l * r) ** 2
                    - 2 * C2 * C3
                    + self.h * B**2
                ) / 4 - l * n6
                n6values.append(m6)
            if not build:
                return n6values[1] - n6values[0]
            assert n6values[1] == n6values[0]
            ms.append(n6values[0])
            raw = self.split(self.Y.quo(G))
            assert raw[-1] == 0
            G += plus(self.low, self.Jinv * (Matrix(ms) - Matrix(raw[8:11])))
            F = self.Y.quo(G)
            assert self.split(F)[8:11] == ms
            shift19 = self.Y.rem(G).nth(19) / self.j
            G += self.Q0.mul_ground(shift19)
            assert self.Y.rem(G).nth(19) == 0
            shift18 = self.Y.rem(G).nth(18) / self.p
            G += poly(shift18)
            F, E = self.Y.div(G)
            assert E.degree() <= 17
            fcode = self.split(F)
            assert fcode[-1] == 0
            # Independently reconstruct the two actual products.
            pair = []
            for i, (l, A) in enumerate(positions):
                Z = plus(self.upper, [A, A * ratios[i], *Cs[i]])
                S = plus(self.upper, [fcode[1 + j] + l * self.R[j] for j in range(4)])
                P = (self.T + (S + Z).mul_ground(QQ(1, 2))) * (
                    self.T + (S - Z).mul_ground(QQ(1, 2))
                )
                assert gap(P - F - G.mul_ground(l), self.old).is_zero
                pair.append(P)
            G0 = (pair[1] - pair[0]).mul_ground(1 / (l1 - l0))
            assert gap(G0 - G, self.old).is_zero
            assert gap(pair[0] - G0.mul_ground(l0) - F, self.old).is_zero
            # Final product with all old readouts.
            err = gap(self.Y - F * G, self.old)
            assert err.degree() <= 17
            return F, G, err

        o = complete(0, 0)
        a = complete(1, 0) - o
        b1 = complete(0, 1) - o
        c = complete(1, 1) - a - b1 - o
        assert b1
        if ratios == (rho, rho):
            assert c == 0

        def evaluate(x):
            x = rat(x)
            y = -(a * x + o) / (b1 + c * x)
            return complete(x, y, True)

        return evaluate, (a, b1, c, o, sig, om)


def canonical(Y, u, v):
    """Compute the independent head data by a formal fourth root."""
    H, L = shape(Y, u, v, 0, 0, 0)
    h = neg(H, L)
    assert h
    # X now denotes the reciprocal variable in these finite series.
    reverse = poly(sum(Y.nth(44 - i) * X**i for i in range(14)))
    l = poly(1 + L.nth(2) * X**2 + L.nth(1) * X**3)
    z = poly(1)
    for i in range(1, 14):
        z += poly(X**i).mul_ground((reverse - z**4 * l**3).nth(i) / 4)
    assert [z.nth(i) for i in (2, 3, 5)] == [H.nth(i) for i in (6, 5, 3)]
    eta = z.nth(9) / h
    xi = 4 * (z * l).nth(13) / h + 2 * eta**2 / 3
    return L, h, z, eta, xi


def prescribed(Y, u, v, r, A, a0, delta):
    L, h, z, eta, xi = canonical(Y, u, v)
    d, e = L.nth(2), L.nth(1)
    B = 4 * h * (-delta / 4 - xi - a0**2 / 3 + 3 * r**2 / 8) / (3 * A)
    lam = eta + r / 4
    Z = Head(
        Y,
        u,
        v,
        z.nth(4) - lam,
        z.nth(6) + (d - u) * lam + A / 4,
        z.nth(7) + (e - v) * lam + B / 4,
        (4 * lam + 2 * r - a0) / 3,
    )
    assert (Z.p, Z.q, Z.R[1], Z.delta, Z.a - 2 * Z.n1) == (A, B, r, delta, a0)
    assert Z.j == -h * delta / 4 and Z.Q0 == plus(Z.upper, Z.R)
    return Z


def audit(Y):
    # Fixed first-square quadratic, including both signs of its minimum.
    for delta in [rat(5), rat(-3), rat(0)]:
        mark = prescribed(Y, 5, 7, rat(-2), rat(11), rat(1), delta)
        if delta:
            fn, pars = mark.section(3, 2, -3)
            fn(5)
    print("fourth root law; prescribed positive, indefinite and square conics checked")

    def get(i, j):
        return Head(Y, 5, 7, -3, i, j, 11)

    zero = get(0, 0)
    one = get(1, 0)
    two = get(0, 1)
    for s, t in [(1, 1), (2, 3), (-3, 7)]:
        Z = get(s, t)
        assert Z.j == zero.j + s * (one.j - zero.j) + t * (two.j - zero.j) + 12 * s * t
        assert (
            Z.h * (Z.m1 - zero.m1 - s * (one.m1 - zero.m1) - t * (two.m1 - zero.m1))
            == 12 * s * t
        )
        assert (Z.n1, Z.p, Z.q, Z.L2, Z.L3) == (
            zero.n1,
            zero.p + 4 * s,
            zero.q + 4 * t,
            zero.L2 + 12 * s,
            zero.L3 + 12 * t,
        )
    assert Z.j * Z.p * Z.L2 * Z.L3 * (Z.p * Z.L3 + Z.q * Z.L2)
    assert Z.L2 == 3 * Z.p and Z.L3 == 3 * Z.q
    fn, pars = Z.section(3, 1, 2)
    a, b, c, _o, sig, om = pars
    m = -a / b
    assert m and m != Z.q / Z.p and c == 0
    pts = [fn(i) for i in range(8)]
    F, G, _error = pts[0]
    Q = (pts[2][1] - pts[1][1].mul_ground(2) + G).mul_ground(QQ(1, 2))
    Q -= poly(Q.nth(0))
    q = Q.nth(8)
    q4 = (Q - Z.H.mul_ground(q)).nth(4)
    assert neg(F * Q, G) == 2 * m * (Z.k4 + 2 * om)
    assert gap((F * Q).quo(G), Z.old) == poly(m * (3 + sig**2) * X**3 / 2)
    z = Symbol("z")
    R = Poly(interpolate([(i, pts[i][2].nth(17)) for i in range(8)], z), z, domain=QQ)
    assert R.degree() == 3
    assert R.nth(3) == 2 * (m - Z.q / Z.p) * (q4 + q * (Z.k4 + om))
    print("degree, distinct real roots", R.degree(), R.count_roots())
    general, params = Z.section(7, 2, 3, ratios=(rat(1), rat(4)))
    assert params[2]
    general(4)
    print("genuine paired products; old shifts and all assigned rows checked")


if __name__ == "__main__":
    audit(poly(X**44))
    audit(poly(X**44 + sum((12 - i % 7) * X**i for i in range(43))))
