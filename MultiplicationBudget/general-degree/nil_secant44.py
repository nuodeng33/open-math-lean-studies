"""A small finite-field check of the two-position map at infinity."""

from typing import NamedTuple

p = 127
DIM = 7


class Dual:
    __slots__ = ("c", "grad")

    def __init__(self, c, grad=(0,) * DIM):
        self.c = c % p
        self.grad = tuple(v % p for v in grad)

    def __neg__(self):
        return Dual(-self.c, [-a for a in self.grad])

    def __add__(self, x):
        if isinstance(x, int):
            return Dual(self.c + x, self.grad)
        if not isinstance(x, Dual):
            return NotImplemented
        return Dual(
            self.c + x.c, [a + b for a, b in zip(self.grad, x.grad, strict=True)]
        )

    __radd__ = __add__

    def __sub__(self, x):
        return self + (-x)

    def __rsub__(self, x):
        return (-self) + x

    def __mul__(self, x):
        if isinstance(x, int):
            return Dual(self.c * x, [a * x for a in self.grad])
        if not isinstance(x, Dual):
            return NotImplemented
        return Dual(
            self.c * x.c,
            [a * x.c + b * self.c for a, b in zip(self.grad, x.grad, strict=True)],
        )

    __rmul__ = __mul__

    def inv(self):
        u = pow(self.c, -1, p)
        return Dual(u, [-u * u * a for a in self.grad])

    def __truediv__(self, x):
        if isinstance(x, int):
            return self * pow(x, -1, p)
        if not isinstance(x, Dual):
            return NotImplemented
        return self * x.inv()

    def __rtruediv__(self, x):
        return self.inv() * x

    def __repr__(self):
        return str((self.c, *self.grad))

    def empty(self):
        return not self.c and not any(self.grad)


def lift(x):
    return Dual(x) if isinstance(x, int) else x


class Jet:
    """Cubic Taylor coefficients in v, each carrying a first differential."""

    def __init__(self, *terms):
        self.v = [lift(q) for q in terms] + [Dual(0)] * (4 - len(terms))

    def __getitem__(self, i):
        return self.v[i]

    def __neg__(self):
        return Jet(*[-u for u in self.v])

    def __add__(self, x):
        if isinstance(x, Jet):
            return Jet(*[a + b for a, b in zip(self.v, x.v, strict=True)])
        return Jet(self.v[0] + x, *self.v[1:])

    __radd__ = __add__

    def __sub__(self, x):
        return self + (-x)

    def __rsub__(self, x):
        return (-self) + x

    def __mul__(self, x):
        if not isinstance(x, Jet):
            return Jet(*[u * x for u in self.v])
        return Jet(*(sum(self[i] * x[k - i] for i in range(k + 1)) for k in range(4)))

    __rmul__ = __mul__

    def inv(self):
        ans = [self.v[0].inv()]
        for i in range(1, 4):
            ans.append(-ans[0] * sum(self[k] * ans[i - k] for k in range(1, i + 1)))
        return Jet(*ans)

    def __truediv__(self, x):
        return self * x.inv() if isinstance(x, Jet) else self * lift(x).inv()

    def __rtruediv__(self, x):
        return self.inv() * x


def add(*pol):
    return [sum(f[i] for f in pol if i < len(f)) for i in range(max(map(len, pol)))]


def times(x, f):
    return [x * v for v in f]


def mul(f, g):
    r = [0] * (len(f) + len(g) - 1)
    for i, x in enumerate(f):
        for j, y in enumerate(g):
            r[i + j] += x * y
    return r


def divide(G):
    R = [Dual(0)] * 11 + [Dual(1)]
    F = [None] * 7
    for i in reversed(range(7)):
        F[i] = R[i + 5]
        for j in range(6):
            R[i + j] -= F[i] * G[j]
    return F, R


def solve(A, rhs):
    n = len(rhs)
    assert len(A) == n and all(len(row) == n for row in A)
    H = [[lift(x) for x in row] + [lift(t)] for row, t in zip(A, rhs, strict=True)]
    det = Dual(1)
    for i in range(n):
        k = next(k for k in range(i, n) if H[k][i].c)
        if i != k:
            H[i], H[k] = H[k], H[i]
            det = -det
        piv = H[i][i]
        det *= piv
        H[i] = [a / piv for a in H[i]]
        for j in range(n):
            if i == j:
                continue
            h = H[j][i]
            H[j] = [a - b * h for a, b in zip(H[j], H[i], strict=True)]
    return [v[-1] for v in H], det


def ratio(n, d):
    return Dual(n) / d


def h():
    return ratio(-1, 3)


class Shape(NamedTuple):
    F: list
    G: list
    r: Dual
    s: Dual
    F1: list
    G1: list
    j: Dual
    F2: list
    G2: list
    m: Dual
    alpha: Dual
    lam: Dual
    ell: Dual
    det: Dual


def layers(args):
    a, b, c, d, alpha, lam, ell = [
        Dual(t, [int(i == k) for k in range(DIM)]) for i, t in enumerate(args)
    ]
    G = [Dual(0), d, c, b, a, Dual(1)]
    G[0] = -divide(G)[1][4] / (2 * b - 3 * a * a)
    F, R = divide(G)
    assert R[4].empty()
    r, s = R[3], R[2]
    cols = (
        [[0] * i + G + [0] * (5 - i) for i in range(6)]
        + [[0] * i + F + [0] * (4 - i) for i in range(4)]
        + [[0, r] + [0] * 9]
    )
    A = list(zip(*cols, strict=True))[1:] + [[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -2]]
    right = add(times(-ratio(2, 3), [0] * 4 + F), [0, -s, -r * h()])
    x, det = solve(A, right[1:] + [-2 * a / 3])
    F1, G1, j = x[:6], x[6:10] + [ratio(2, 3)], x[10]
    y, det2 = solve(A, times(-1, mul(F1, G1))[1:] + [0, ratio(1, 9)])
    assert (det2 - det).empty()
    F2, G2, m = y[:6], y[6:10], y[10]
    assert (G1[3] - 2 * a + 2 * j).empty()
    assert F2[5].empty() and (G2[3] - ratio(1, 3) + 2 * m).empty()
    return Shape(F, G, r, s, F1, G1, j, F2, G2, m, alpha, lam, ell, det)


def tests_at(S, A, C, l0, l1, u):
    F, G, _r, _s, F1, G1, j, F2, G2, m, alpha, lam, ell, _ = S
    a, b = G[4], G[3]
    P = A * u + C
    B = 2 * a * a - b - P + a * u
    D = u * u - 4 * P

    def mark(F, G, k):
        return F[k] + (a + u) * G[k]

    def raw(y):
        J = (u * B - y * D) / 2
        K = (B * B - y * y * D) / 4
        ph3 = mark(F, G, 3) - J
        ph2 = mark(F, G, 2) - K
        c0 = mark(F1, G1, 3) - h() * B - j * u - 2 * P
        c1 = mark(F1, G1, 2) - j * B - J - h() * ph3
        c2 = mark(F1, G1, 1) - j * ph3 - ph2
        d0 = mark(F2, G2, 3) - u * m - h() * (2 * j + u)
        d1 = mark(F2, G2, 2) - B * m - h() * c0 - j * j - j * u - P
        d2 = mark(F2, G2, 1) - j * c0 - c1 - m * ph3
        f = c2 - (B - y * u) * c0 / 2 - y * c1
        q = d2 - (B - y * u) * d0 / 2 - y * d1
        E = u * c0 - 2 * c1
        H = u * d0 - 2 * d1
        goal = u * l0 + l1
        L = (
            D * (ph3 * ell + ph2 * (1 + 7 * lam / 3) - goal)
            - D * ((11 * lam - 9) / 33) * f
        )
        L += alpha * (D * c0 * d0 - E * H) / 2 + lam * (D * c0 * c0 - E * E) / 2
        return f, q, L

    f0, q0, r0 = raw(a - A)
    f1, q1, r1 = raw(a - A + 1)
    f2 = -11 * D / 12
    f1 -= f0 + f2
    q1 -= q0
    r1 -= r0
    f, q, T = raw(a - A + 2)
    assert (
        (f - f0 - 2 * f1 - 4 * f2).empty()
        and (q - q0 - 2 * q1).empty()
        and (T - r0 - 2 * r1).empty()
    )
    return f0 * q1 * q1 - f1 * q1 * q0 + f2 * q0 * q0, r0 * q1 - r1 * q0


def no_extra(S, Y, L):
    A = S.G[4] - Y[0]
    C = -Y[1]
    vals = [tests_at(S, A, C, L[0][0], L[1][0], Dual(i)) for i in range(6)]
    rows = [[i**j for j in range(6)] for i in range(6)]
    pair = []
    for col in zip(*vals, strict=True):
        part, _ = solve(rows, col)
        assert part[4].empty() and part[5].empty()
        pair.append([t.c for t in part[:4]])
    basis = []
    for poly in pair:
        for i in range(3):
            basis.append([0] * i + poly + [0] * (2 - i))
    _, res = solve(basis, [0] * 6)
    print("  finite cubics in increasing order", pair)
    return res.c


def upper_test(S):
    F, G, r, s, F1, G1, j, F2, G2, m, _alpha, _lam, _ell, _ = S
    a = G[4]
    cols = [[0] * i + G + [0] * (4 - i) for i in range(5)] + [
        [0] * i + F + [0] * (3 - i) for i in range(4)
    ]
    cols.append(add(mul(F1, G2), mul(F2, G1), [0] * 10))
    cols.append(add(times(2, mul(F1, G1)), [7 * s / 3, -r / 3]))
    cols.append([r] + [0] * 9)
    mat = list(zip(*cols, strict=True))
    mat.append([0] * 8 + [1, 0, -ratio(4, 3), 0])
    mat.append([0, 0, 0, 1, 0, 0, 0, 0, a, 2 * m / 3, 4 * j / 3, -2])
    _, d = solve(mat, [0] * 12)
    return d.c


def position(S, v, Y, z, third=False):
    F, G, _r, _s, F1, G1, j, F2, G2, m, alpha, lam, ell, _ = S
    a, b = G[4], G[3]
    x = a - Y
    b0 = 2 * a * a - b
    D = 1 - 4 * v * x
    B = Y + b0 * v
    J = (b0 + 4 * x * Y - z * D) / 2
    K = (2 * b0 * Y + 4 * x * Y * Y - 2 * z * Y * D + v * (b0 * b0 - z * z * D)) / 4
    y = Y + v * z

    def mark(F, G, k):
        return G[k] + v * (F[k] + a * G[k])

    phi3 = mark(F, G, 3) - J
    phi2 = mark(F, G, 2) - K
    c0 = mark(F1, G1, 3) - h() * B - j - 2 * x
    c1 = mark(F1, G1, 2) - j * B - J - h() * phi3
    c2 = mark(F1, G1, 1) - j * phi3 - phi2
    d0 = mark(F2, G2, 3) - m - h() * (2 * j * v + 1)
    d1 = mark(F2, G2, 2) - B * m - h() * c0 - v * j * j - j - x
    d2 = mark(F2, G2, 1) - j * c0 - c1 - m * phi3
    f = c2 - (b0 - z) * c0 / 2 - y * c1
    q = d2 - (b0 - z) * d0 / 2 - y * d1
    # Replace the first equation by f + (2j / M) q to diagonalize at v=0.
    if not third:
        return f + 2 * j * q / (-ratio(1, 3) - 2 * m), q
    g = 1 + 7 * lam / 3
    tg = 1 - lam / 3
    L4 = v * (2 * tg + 2 * lam * h() * h())
    L3 = (
        2 * ell * v + tg + g + 2 * alpha * h() * m * v + 2 * lam * h() * (2 * j * v + 1)
    )
    L2 = (
        ell
        + 2 * x * g
        + B * tg
        + alpha * (2 * j * m * v + m + d0 * h())
        + 2 * lam * (j * j * v + j + x + c0 * h())
    )
    L1 = (
        B * ell
        + J * g
        + phi3 * tg
        + alpha * (c0 * m + d0 * j + d1)
        + 2 * lam * (c0 * j + c1)
    )

    def cross(a, b, c, d):
        return (a * d + c * b - 2 * x * a * c - 2 * v * b * d) / D

    L0 = (
        phi3 * ell
        + phi2 * g
        + alpha * cross(c0, c1, d0, d1)
        + lam * cross(c0, c1, c0, c1)
    )
    return [L0, L1, L2, L3, L4]


def cubic(S):
    b0, b1, b2, b3 = [position(S, Dual(0), Dual(i), Dual(0))[0] for i in (0, 1, -1, 2)]
    c3 = (b3 - 3 * b1 + 3 * b0 - b2) / 6
    c2 = (b1 + b2 - 2 * b0) / 2
    c1 = (b1 - b2) / 2 - c3
    assert (c3 + ratio(11, 3)).empty()
    return [b0, c1, c2, c3]


def contact(S, pol, root):
    # First solve the cubic over the dual numbers.
    der = pol[1] + 2 * root * pol[2] + 3 * root * root * pol[3]
    Y = Dual(root) - position(S, Dual(0), Dual(root), Dual(0))[0] / der
    M = -ratio(1, 3) - 2 * S.m
    z = -position(S, Dual(0), Y, Dual(0))[1] / M
    der = pol[1] + 2 * Y * pol[2] + 3 * Y * Y * pol[3]
    v = Jet(0, 1)
    Y, z = Jet(Y), Jet(z)
    # Both diagonal pivots are independent of v.
    for n in range(1, 4):
        Y.v[n] = -position(S, v, Y, z)[0][n] / der
        z.v[n] = -position(S, v, Y, z)[1][n] / M
    vals = position(S, v, Y, z)
    assert all(x.empty() for row in vals for x in row.v)
    blocks = position(S, v, Y, z, True)
    L = [[q.v[i] for q in blocks] for i in range(4)]
    F, G, r, s, F1, G1, _j, F2, G2, _m, alpha, lam, ell, _ = S
    H = add(F, times(-G[4], G))
    W = add(
        mul(H, L[0]),
        mul(G, L[1]),
        times(alpha, add(mul(F1, G2), mul(F2, G1))),
        times(2 * lam, mul(F1, G1)),
        [r * ell + s * (1 + 7 * lam / 3), r * (1 - lam / 3)],
    )
    assert (W[9] - 4).empty() and W[10].empty()
    # Reduce v^2 by v^2 = sigma*v - pi and take the two first derivatives.
    ds = mul(G, L[2])
    dq = times(-1, add(mul(H, L[2]), mul(G, L[3])))
    A = [[*(w.grad), ds[i].c, dq[i].c] for i, w in enumerate(W[:9])]
    _, K = solve(A, [0] * 9)
    res = no_extra(S, Y, L)
    return K.c, res


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    values = [-2, 2, 0, 1, 1, 1, 1]
    S = layers(values)
    pol = cubic(S)
    upper = upper_test(S)
    numbers = [x.c for x in pol]
    roots = [
        i for i in range(p) if not sum(c * i**k for k, c in enumerate(numbers)) % p
    ]
    pivot = (-ratio(1, 3) - 2 * S.m).c
    assert (S.G[0].c, S.det.c, upper, pivot) == (126, 30, 42, 100)
    assert numbers == [117, 124, 71, 81] and roots == [31, 51, 99]
    print("prime", p, "parameters", values, "e", S.G[0].c)
    print("lower determinant", S.det.c, "upper determinant", upper, "M", pivot)
    print("cubic in increasing order", numbers, "roots", roots)
    for Y, answer in zip(roots, [(58, 113), (102, 117), (75, 83)], strict=True):
        K, res = contact(S, pol, Y)
        print("Y", Y, "Jacobian determinant", K, "Sylvester determinant", res)
        assert (K, res) == answer
    print("PASS")


if __name__ == "__main__":
    main()
