"""Coordinates and all 24 transverse derivatives of the same ordered B maps."""

from flint import nmod_poly as Poly

if not __debug__:
    raise RuntimeError("Enable assertions")

p = 1000003
X = Poly([0, 1], p)
ONE = Poly([1], p)
ZERO = Poly([], p)
Y = [i * i + 1 if i not in (0, 1, 2, 4) else 0 for i in range(31)] + [0, 1]
A, d, q = 1, 2, 4
half = pow(2, -1, p)
qi = pow(q, -1, p)
tags = (3, *range(5, 31))
H = (*range(17, 33), 15)
J0 = (16, 13, 11, 9, 7)


class Circuit:
    def __init__(self, N, x):
        self.N = N
        self.x = x
        self.r = X
        assert N.gcd(N.derivative()) == ONE

    def red(self, u):
        return (u * ONE) % self.N

    def inv(self, u):
        h, v, _ = self.red(u).xgcd(self.N)
        assert h == ONE
        return v

    def mul(self, S, T):
        vals = [ZERO] * (len(S) + len(T) - 1)
        for i, u in enumerate(S):
            if u:
                for j, v in enumerate(T):
                    if v:
                        vals[i + j] = vals[i + j] + u * v
        return [self.red(w) for w in vals]

    def linear(self, rows):
        # Gaussian elimination in a product of finite fields. If no single
        # entry is a unit, complete the pivot on the missing components.
        n = len(rows)
        R = [list(map(self.red, row)) for row in rows]
        for j in range(n):
            for i in range(j + 1, n):
                g = R[j][j].gcd(self.N)
                if g == ONE:
                    break
                w = self.N // g
                R[j][j:] = [
                    self.red(u + w * v) for u, v in zip(R[j][j:], R[i][j:], strict=True)
                ]
            inv = self.inv(R[j][j])
            R[j][j:] = [self.red(v * inv) for v in R[j][j:]]
            for i in range(n):
                if i != j and R[i][j]:
                    w = R[i][j]
                    R[i][j:] = [
                        self.red(u - w * v)
                        for u, v in zip(R[i][j:], R[j][j:], strict=True)
                    ]
        return [row[n:] for row in R]

    def high(self):
        x = self.x
        k = (Y[30] - 3 * A) * half % p
        ell = (Y[29] - 3 * x) * half
        chi = (
            (5 * A * x - A * Y[29] - x * Y[30]) * half
            + Y[27] * pow(3, -1, p)
            - Y[30] * Y[29] * pow(6, -1, p)
        )
        self.inv(x * (chi - A * ell - x * k + 2 * k * ell))
        L = [ZERO, ell, k, ZERO, ONE]

        def root(y, c):
            D = [c, y, self.r, chi, d, x, A, ZERO, ONE]
            R = D[::-1]
            cube = self.mul(R, self.mul(R, R))
            T = [ONE]
            W = [ONE]
            for i in range(1, 18):
                a = Y[32 - i] + (q * q * cube[i - 8] if i >= 8 else ZERO)
                v = self.red(a - sum(R[j] * W[i - j] for j in range(1, min(i, 8) + 1)))
                T.append(
                    self.red((v - sum(T[j] * T[i - j] for j in range(1, i))) * half)
                )
                W.append(v)
            return D, T, T[13], self.red(T[17] + k * T[15] + ell * T[14])

        V = root(ZERO, ZERO)[2]
        y = self.red(-V * self.inv(root(ONE, ZERO)[2] - V))
        a = root(y, ZERO)[3]
        c = self.red(-a * self.inv(root(y, ONE)[3] - a))
        D, T, F, G = root(y, c)
        assert not F and not G
        return D, L, T

    def build(self, m):
        D, L, T = self.data
        M = T[12::-1]
        M[0] = self.red(M[0] + m)
        N = [q * u for u in D]
        N[4] += qi * m
        N[2] += qi * (L[2] * m - T[14])
        N[1] += qi * (L[1] * m - T[15])
        N = [self.red(u) for u in N]
        P = [u + at(N, i) for i, u in enumerate(M)]
        DN = self.mul(D, N)
        base = self.mul(D, self.mul(P, [u - at(N, i) for i, u in enumerate(M)]))
        assert all(not self.red(base[i] - Y[i]) for i in H)

        def row(i):
            return [at(P, i - j) for j in (0, 1, 2, 4)] + [
                -2 * DN[i] + 2 * m * qi * at(P, i),
                Y[i] - base[i],
            ]

        sol = [s[0] for s in self.linear([row(i) for i in J0])]

        def rem(i):
            R = row(i)
            return self.red(R[-1] - sum(u * v for u, v in zip(R[:5], sol, strict=True)))

        b = rem(8)
        h5 = self.red(rem(5) - D[5] * b)
        h3 = self.red(rem(3) - D[3] * b)
        v0, v1, v2, v4, a = sol
        V = [self.red(v0 + 2 * m * a * qi), v1, v2, ZERO, v4]
        N[0] += a
        rho = self.red(b + a * a)
        return h5, h3, (D, M, N, V, rho)

    def mulroot(self):
        samples = [self.build(j)[:2] for j in (0, 1, -1, 2)]

        def cubic(a, b, c, d):
            u = self.red((b + c) * half - a)
            v = self.red((d - a - 4 * u - b + c) * pow(6, -1, p))
            return [a, self.red((b - c) * half - v), u, v]

        a, b = [cubic(*row) for row in zip(*samples, strict=True)]
        while b:
            inv = self.inv(b[-1])
            while len(a) >= len(b):
                j = len(a) - len(b)
                w = self.red(inv * a[-1])
                for i, u in enumerate(b):
                    a[i + j] = self.red(a[i + j] - w * u)
                while a and not a[-1]:
                    a.pop()
            a, b = b, a
        assert len(a) == 2
        return self.red(-a[0] * self.inv(a[1]))

    def verify(self, j):
        self.data = self.high()
        m = self.mulroot()
        r5, r3, (D, M, N, V, rho) = self.build(m)
        assert not r5 and not r3
        assert M[7] == D[3] + A * M[9] + self.x * M[10] - 2 * A * self.x
        mm = self.mul(M, M)
        nn = self.mul(N, N)
        E = [self.red(w - at(nn, i)) for i, w in enumerate(mm)]
        E[0] += rho
        P = [w + at(N, i) for i, w in enumerate(M)]
        Z = self.mul(D, E)
        PV = self.mul(P, V)
        indices = [i for i in tags if i not in (6, 10, 12, 14) or i == j]
        assert len(indices) == 24
        assert all(not self.red(Z[i] + at(PV, i) - Y[i]) for i in indices + [31, 32])
        DN = self.mul(D, N)
        DM = self.mul(D, M)
        B = [self.red(at(V, i) - 2 * w) for i, w in enumerate(DN)]
        C = [self.red(at(V, i) + 2 * w) for i, w in enumerate(DM)]
        W = [self.red(w + q * at(B, i)) for i, w in enumerate(E)]
        J = []
        for i in indices:
            z = at(C, i - 7)
            row = [
                at(W, i - 5) + z * (M[10] - 2 * A),
                at(W, i - 3) + z,
                at(W, i - 2),
                at(W, i - 1),
                at(W, i),
            ]
            row.extend([at(C, i - 10) + self.x * z, at(C, i - 9) + A * z])
            row.extend(at(C, i - k) for k in (8, 6, 5, 4, 3, 2, 1, 0))
            row.extend(at(B, i - k) for k in (4, 2, 1, 0))
            row.extend(at(P, i - k) for k in (4, 2, 1, 0))
            row.append(at(D, i))
            assert len(row) == 24
            J.append(row)
        self.linear(J)
        print(
            "slot",
            j,
            "verified",
            self.N.degree(),
            "ordered regular solutions",
            flush=True,
        )
        return [self.red(Z[i] + at(PV, i)) for i in (6, 10, 12, 14)]


def at(v, i):
    return v[i] if 0 <= i < len(v) else ZERO


if __name__ == "__main__":
    from three_data import WITNESS

    assert all(p % k for k in range(2, 1001))
    for j, L in [(14, 1155), (6, 1677), (12, 1411), (10, 1412)]:
        v, w = WITNESS[j]
        f = Circuit(Poly(list(v), p), Poly(list(w), p))
        assert f.N.degree() == L
        f.verify(j)
