"""Check ordinary weak wall formulas using products in F_1009[X][e]/(e^4).
Use increments making the transverse coordinate equal e, even when
the printed formula includes a divided difference in that coordinate.
"""

from flint import nmod_mat, nmod_poly

from wall_fields44 import candidates, polar, samples

p = 1009


def poly(v):
    return nmod_poly(v, p)


def aspoly(a):
    if isinstance(a, nmod_poly):
        return a
    return poly([int(a)])


def asseries(u):
    return u if isinstance(u, Series) else Series(u)


class Series:
    def __init__(self, u=0, v=0, w=0, q=0):
        self.terms = (aspoly(u), aspoly(v), aspoly(w), aspoly(q))

    def __add__(self, other):
        b = asseries(other)
        return Series(*(v + w for v, w in zip(self.terms, b.terms, strict=True)))

    __radd__ = __add__

    def __neg__(x):
        return Series(*(-q for q in x.terms))

    def __sub__(x, y):
        return x + (-y)

    def __rsub__(x, y):
        return y + (-x)

    def __mul__(x, y):
        a, b, c, d = x.terms
        if not isinstance(y, Series):
            y = aspoly(y)
            return Series(a * y, b * y, c * y, d * y)
        u, v, w, t = y.terms
        return Series(
            a * u, a * v + b * u, a * w + b * v + c * u, a * t + b * w + c * v + d * u
        )

    __rmul__ = __mul__

    def __truediv__(x, y):
        y = asseries(y)
        assert all(r.degree() <= 0 for r in y.terms)
        a, b, c, d = [int(r[0]) for r in y.terms]
        s = pow(a, -1, p)
        return x * Series(
            s,
            -s * s * b,
            (s * b * b - c) * s * s,
            (-s * s * b**3 + 2 * b * c * s - d) * s * s,
        )

    def __getitem__(self, i):
        return Series(*(int(a[i]) for a in self.terms))

    def shift(self):
        a, b, c, d = self.terms
        assert a == 0
        return Series(b, c, d)


X = Series(poly([0, 1]))
S = X * X
Q = S * S


def lin(us, vs):
    return sum(a * b for a, b in zip(us, vs, strict=True))


def genuine(z, mode):
    L = Q + z[0] * S + z[1] * X
    H = Q * Q + lin(z[2:8], [Q * S, Q * X, Q, X * S, S, X])
    T = H * L
    low = [H, Q, S, X]
    V = [T, *low, 1]
    m = T + lin(z[8:12], low)
    r = H + lin(z[12:15], low[1:])
    n = lin(z[15:19], low)
    if mode in ("D", "fold"):
        k = lin(z[19:23], low)
        A = (m + n) * (m - n) + z[23] * (r + k) * (r - k)
        B = ((m + n + r + k) * (m - n + r - k) - (m + n - r - k) * (m - n - r + k)) / 4
        F = A + z[24] * B
        G = B
    else:
        i, j = (X, S) if mode == "X" else (S, X)
        k = lin(z[19:22], [H, Q, j])
        diff = i + z[23] * k
        A = m * m - (diff * diff - i * i).shift()
        B = (m + z[22] * r + n) * (m + z[22] * r - n)
        F = A + z[24] * (B - A)
        G = (B - A) / (2 * z[22])
    return (F + lin(z[25:31], V)) * (G + lin(z[31:37], V)) + lin(z[37:39], V[:2])


def positions(z, mode):
    l, m = z[:2]
    u, v = z[2] - 2 * l, z[3] - 2 * m
    ell, x = z[29:31]
    h3 = z[5]
    if mode in ("Q1", "Q2"):
        A, C, D, E = z[31:35]
        k = 2 * E - u * D - v * C
        j = x * k - x * x * C * D
        h3 = (u * v - j) / 2 + z[2] * m + z[3] * l - 2 * l * m
    elif mode == "B0":
        s, t, c, alpha, g, k, i, n = z[31:]
        d = v * c / u + x * g
        h3 = (u * v - c * d / (s * s * t * t)) / 2 + z[2] * m + z[3] * l - 2 * l * m
    L = Q + l * S + m * X
    H = Q * Q + lin([*z[2:5], h3, *z[6:8]], [S * Q, X * Q, Q, S * X, S, X])
    T = H * L
    low = [H, L, S, X]
    V = [T, *low, 1]
    P = lin(z[8:12], low)
    R = H + lin(z[12:15], low[1:])

    def bar(D):
        piece = Series(0)
        for i, term, keep in [
            (16, H * H, True),
            (12, T, False),
            (10, H * S, True),
            (9, H * X, True),
            (8, H, False),
            (6, L * S, True),
            (5, L * X, True),
            (4, Q, False),
            (3, S * X, True),
            (2, S, False),
            (1, X, False),
            (0, 1, False),
        ]:
            t = D[i] * term
            if keep:
                piece += t
            D = D - t
        assert all(r == 0 for r in D.terms)
        return piece

    def finite(ell, Z):
        return bar((P + ell * R + Z) * (P + ell * R - Z)) / 4

    if mode in ("I", "J"):
        if mode == "J":
            R = H + z[12] * L + x * (z[13] * S + z[14] * X)
            alt = H - z[12] * L
        else:
            alt = R
        Z = alt + x * lin(z[35:], low)
        middle = bar((x * P + R + Z) * (x * P + R - Z)).shift() / 4
        at = finite(ell, lin(z[31:35], low))
        N = (middle - x * at) / (1 - x * ell)
        M = at - ell * N
    elif mode == "B0":

        def B(a):
            return a * L + (a * u + c / a) * S / 2 + (a * v + d / a) * X / 2

        step = x * x * z[5]
        ratio = (t * u + c / t) / (s * u + c / s)
        z1 = B(s) + (x * ratio + x * x * alpha) * H + step * lin([k, i, n], [L, S, X])
        z2 = B(t) + x * H
        at = finite(ell, z2)
        N = (finite(ell + step, z1) - at).shift().shift() / z[5]
        M = at - ell * N
    elif mode in ("A", "B"):
        if mode == "A":
            a, b, c, d, e, i, k, n = z[31:]
            z1 = (a + x * c) * H + (b + x * d) * L + x * e * S + x * i * X
            z2 = a * H - b * L + x * k * S + x * n * X
        else:
            s, t, c, a, b, k, i, n = z[31:]
            h = h3 - u * m - v * l - 2 * l * m
            d = (u * v - 2 * h) * s * s * t * t / c

            def B(a):
                return a * L + (a * u + c / a) * S / 2 + (a * v + d / a) * X / 2

            z1 = B(s) + x * lin([a, k, i, n], low)
            z2 = B(t) + x * b * H
        at = finite(ell, z2)
        N = (finite(ell + x, z1) - at).shift()
        M = at - ell * N
    else:

        def quarter(lam, A, C, D, t):
            A0 = L + (u + C * x * t) * S / 2 + (v + D * x * t) * X / 2 + x * t * A * H
            trial = x * t * (P + lam * R) * (P + lam * R) - A0 * A0
            return bar(trial).shift() / (4 * t)

        at = quarter(ell, A, C, D, 1)
        if mode == "Q1":
            alt = finite(z[5], lin(z[35:], low))
        else:
            alt = quarter(z[5], *z[35:])
        N = (alt - at) / (z[5] - ell)
        M = at - ell * N
    F = T * (T + P) + M + lin(z[15:21], V)
    G = T * R + N + lin(z[21:27], V)
    return F * G + lin(z[27:29], V[:2])


def check(raw, mode, y, J):
    if mode in ("D", "S", "X", "fold"):
        chart, ind = genuine, 23
    else:
        chart, ind = positions, 30
    for i in range(39):
        v = [int(k == i) for k in range(39)]
        v[ind] = 1
        z = [Series(r, v[j]) for j, r in enumerate(raw)]
        Y = chart(z, mode)
        assert int(Y.terms[0][44]) == 1 and int(Y.terms[0][43]) == 0
        assert Y.terms[1].degree() <= 42
        for j, k in enumerate([3, *range(5, 43)]):
            want = sum(t * int(m) for t, m in zip(v, J[:, j], strict=True)) % p
            assert int(Y.terms[0][k]) == y[j] and int(Y.terms[1][k]) == want, (
                mode,
                i,
                k,
                want,
                Y.terms[1][k],
            )


def run():
    z = []
    state = 3107
    for i in range(39):
        state = 48271 * state % 2147483647
        z.append(state % p)
    for mode in ["D", "X", "S", "fold", "I", "J", "A", "B", "B0", "Q1", "Q2"]:
        if mode in ["D", "X", "S", "fold"]:
            raw = z.copy()
            if mode != "fold":
                raw[23] = 0
            y, J = polar(raw, mode)
        else:
            raw, y, J = next(samples(mode))
        check(raw, mode, y, J)
        d = int(nmod_mat(J.tolist(), p).det())
        print(mode, "all 39 derivatives agree, determinant", d)

    for mode in ["fold", "D", "X", "S", "Q1", "Q2"]:
        it = candidates(mode, True)
        for i in range(605):
            raw, y, J, n = next(it)
            check(raw, mode, y, J)
            ok = (
                (0, 0) if mode == "fold" else (23 if mode in ("D", "X", "S") else 30, 1)
            )
            for j, q in enumerate((J @ n) % p):
                assert q == ok[1] * (j == ok[0])
        print(
            mode, "verified 605 complete derivatives and conormal equations", flush=True
        )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    run()
