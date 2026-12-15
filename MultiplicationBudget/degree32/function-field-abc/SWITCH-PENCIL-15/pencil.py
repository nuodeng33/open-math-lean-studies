"""First and mixed derivative checks for the conormal pencil."""

from flint import nmod_mat, nmod_poly


if not __debug__:
    raise RuntimeError("Run with assertions")

p = 65521
Z = nmod_poly([], p)
O = nmod_poly([1], p)
tau = nmod_poly([0, 1], p)
den = None
slots = [3, *range(5, 31)]
low = [8, 6, 5, 3]
W = [0, 1, 2, 3, 4, 5, 6, 8]


def mul(a, b):
    c = a * b
    if den is not None and isinstance(c, nmod_poly):
        return c % den
    return c


def zero(n):
    return [Z] * n


def dot(a, b):
    return sum((mul(x, y) for x, y in zip(a, b)), Z)


class Jet:
    def __init__(self, f, grad):
        self.f = f
        self.grad = grad

    def __add__(self, b):
        if not isinstance(b, Jet):
            return Jet(self.f + b, self.grad)
        return Jet(self.f + b.f, [x + y for x, y in zip(self.grad, b.grad)])

    __radd__ = __add__

    def __neg__(self):
        return Jet(-self.f, [-x for x in self.grad])

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return -self + b

    def __mul__(self, b):
        if not isinstance(b, Jet):
            return Jet(mul(self.f, b), [mul(x, b) for x in self.grad])
        return Jet(
            mul(self.f, b.f),
            [mul(x, b.f) + mul(self.f, y) for x, y in zip(self.grad, b.grad)],
        )

    __rmul__ = __mul__


def basis(n, i):
    r = zero(n)
    r[i] = O
    return r


def jetrow(x):
    return [Jet(v, basis(len(x), i)) for i, v in enumerate(x)]


def jet2(x, z):
    return [Jet(v, [w]) for v, w in zip(jetrow(x), [Jet(x1, zero(len(x))) for x1 in z])]


def sq(M, i):
    return sum((M[j] * M[i - j] for j in range(len(M)) if 0 <= i - j < len(M)), 0)


def chart(c, xs):
    M = list(xs[:15]) + [0, 1]
    x, y, z = M[14], M[13], M[11]
    q, j, a, b, n4, n2, n1, lam, L, K, r = xs[15:]
    d, f = x - a, y - b
    g = z - a * f - b * d
    mu = M[12] - a * d
    H6 = M[10] - b * f - d * mu
    H5 = M[9] - a * g - f * mu
    H3 = M[7] - g * mu - a * H5 - b * H6
    A, B, C = x - 2 * a, y - 2 * b, z - 2 * a * y - 2 * b * x + 6 * a * b
    u, w, D = [(0, L, K), (L, 0, K), (L, K, 0)][c]
    H = D + (y - 3 * b) * u + (x - 3 * a) * w
    N = [
        0,
        n1,
        n2,
        q * H3 + j * C + H,
        n4,
        q * H5 + j * B + w,
        q * H6 + j * A + u,
        q * g,
        j,
        q * f,
        q * d,
        0,
        q,
    ]
    star = {8: 1, 6: A, 5: B, 3: C}
    off = {6: u, 5: w, 3: H}
    value = star if c == 2 else off
    out = [
        sq(M, i) - sq(N, i) + (lam * N[i] if i < len(N) else 0) + r * value.get(i, 0)
        for i in slots
    ]
    # Multiply the transverse column by D in F0,F1 or 2uw in F2.
    h = [D, D, 2 * u * w][c]
    dh = [{6: 1, 3: y - 3 * b}, {5: 1, 3: x - 3 * a}, {3: 1}][c]
    scl = [2 * w * r, 2 * u * r, r][c]
    src = off if c == 2 else star
    col = [
        h
        * sum(
            (
                (lam - 2 * N[0] if i == l else -2 * N[i - l]) * b1
                for l, b1 in dh.items()
                if 0 <= i - l < len(N)
            ),
            0,
        )
        + scl * src.get(i, 0)
        + (r * h * dh.get(i, 0) if c != 2 else 0)
        for i in slots
    ]
    return out, col, M, [q * q, q * q * A, q * q * B, q * q * C]


def weights(c):
    wt = [*range(16, 1, -1), 4, 8, 2, 3, 12, 14, 15, 16]
    wt.extend([(11, 13, 16), (10, 13, 16), (10, 11, 24)][c])
    k = sum(32 - i for i in slots) - sum(wt) + [13 - 10, 13 - 11, 21 - 13][c]
    return wt, k


def sample(wt):
    return [
        ((i + 11) ** 5 + 17) * O + ((i + 7) ** 3 + 21) * tau**w
        for i, w in enumerate(wt)
    ]


def detint(M, n):
    v = [
        int(nmod_mat([[int(y(i)) for y in row] for row in M], p).det())
        for i in range(n + 1)
    ]
    f = Z
    pol = O
    fac = 1
    for i in range(n + 1):
        a = (v[i] - int(f(i))) * pow(fac, -1, p) % p
        f += a * pol
        pol = pol * (tau - i)
        fac = fac * (i + 1) % p
    return f


def curve(c):
    wt, k = weights(c)
    t = sample(wt)
    Y, B, M, Vs = chart(c, jetrow(t))
    mat = [f.grad + [b.f] for f, b in zip(Y, B)]
    K = detint(mat, k)
    return wt, k, t, mat, K


def inv(x):
    g, a, _ = x.xgcd(den)
    assert g.is_one(), ("not a unit", g.degree())
    return a % den


def solve(A, rhs):
    n = len(A)
    mat = [row + q for row, q in zip(A, rhs)]
    det = O
    for j in range(n):
        k = next(k for k in range(j, n) if mat[k][j].gcd(den).is_one())
        if j != k:
            mat[j], mat[k] = mat[k], mat[j]
            det = -det
        u = mat[j][j]
        det = mul(det, u)
        v = inv(u)
        mat[j][j:] = [mul(x, v) for x in mat[j][j:]]
        for k in range(n):
            if k == j or not mat[k][j]:
                continue
            v = mat[k][j]
            mat[k][j:] = [x - mul(v, y) for x, y in zip(mat[k][j:], mat[j][j:])]
    return det, [row[n:] for row in mat]


def transpose(X):
    return [list(row) for row in zip(*X)]


def matvec(A, b):
    return [dot(row, b) for row in A]


def conormal(c, t, A):
    t = [v % den for v in t]
    A = [[v % den for v in row] for row in A]
    d, AI = solve([row[:26] for row in A[:26]], [basis(26, j) for j in range(26)])
    lam0 = [-v for v in matvec(transpose(AI), A[-1][:26])] + [O]
    col = [row[-1] for row in A]
    assert dot(col, lam0).is_zero()
    vec = matvec(AI, col[:26])
    Y, B, M, V = chart(c, jet2(t, vec))
    k = [
        dot([bb.f.grad[i] - yy.grad[0].grad[i] for bb, yy in zip(B, Y)], lam0)
        for i in range(len(t))
    ]
    # Each entry k is a partial derivative of det(A|B) divided by d.
    lam1 = matvec(transpose(AI), k) + [Z]
    kt = dot([r.derivative() for r in t], k)
    assert kt.gcd(den).is_one()
    m = t[:15] + [Z, O]
    ys = [v.f.f for v in Y]
    V = [v.f.f for v in V]
    return lam0, lam1, m, ys, V, d, kt


def matrix_data(lam, m, ys):
    L = {i: v for i, v in zip(slots, lam)}
    H = [[L.get(i + j, Z) for i in W] for j in W]
    c = [dot(m, [L.get(i + j, Z) for i in range(len(m))]) for j in W]
    d = dot(lam, [sq(m, i) - yy for i, yy in zip(slots, ys)])
    return H, c, d


def pencil(coords):
    l0, l1, m, ys, V = coords
    H0, c0, d0 = matrix_data(l0, m, ys)
    H1, c1, d1 = matrix_data(l1, m, ys)
    assert d0.is_zero() and not any(c0)
    Q = lambda r, u, v, w: (
        mul(
            r,
            2 * w
            + mul(m[13], u)
            + mul(m[14], v)
            - mul(2 * m[11] - mul(m[14], m[13]), r),
        )
        - 3 * mul(u, v)
    )
    assert Q(*V).is_zero()
    df, sol = solve(H0, [[v] for v in c1])
    gf = [u[0] for u in sol]
    v1 = [gf[W.index(i)] for i in low]
    extra = Q(*[x + y for x, y in zip(V, v1)]) - Q(*v1)
    assert d1.is_zero() and extra.is_zero()
    A = []
    B = []
    for t0 in range(16):
        H = [[z1 + z0 * t0 for z1, z0 in zip(y1, y0)] for y1, y0 in zip(H1, H0)]
        det, sol = solve(H, [[v] for v in c1])
        g = [-mul(x[0], det) for x in sol]
        A.append(mul(d1, det) + dot(c1, g))
        z = [mul(x, det) + 2 * g[W.index(i)] for i, x in zip(low, V)]
        B.append(Q(*z))

    def interp(arr):
        f = zero(len(arr))
        pol = O
        fac = 1
        for i, z in enumerate(arr):
            yy = sum((v * pow(i, k, p) for k, v in enumerate(f)), Z)
            r = (z - yy) * pow(fac, -1, p)
            for j in range(i + 1):
                f[j] = f[j] + r * int(pol[j])
            pol *= tau - i
            fac = fac * (i + 1) % p
        return f

    g, h = interp(A), interp(B)
    assert not any(g[8:]) and not h[15]
    return g[:8], h[:15], df


def resultant(P, Q):
    # Test homogeneous resultant by invertibility of Sylvester.
    a = len(P) - 1
    b = len(Q) - 1
    X = [zero(i) + P + zero(b - 1 - i) for i in range(b)]
    X += [zero(i) + Q + zero(a - 1 - i) for i in range(a)]
    return solve(X, [[] for _ in X])[0]


def edge(k, xs):
    m = list(xs[:15]) + [0, 1]
    x, y, z = m[14], m[13], m[11]
    q, j, a, b, n4, n2, n1, lam, r, s, t, l = xs[15:]
    d, f = x - a, y - b
    g = z - a * f - b * d
    mu = m[12] - a * d
    H6 = m[10] - b * f - d * mu
    H5 = m[9] - a * g - f * mu
    H3 = m[7] - g * mu - a * H5 - b * H6
    A, B, C = x - 2 * a, y - 2 * b, z - 2 * a * y - 2 * b * x + 6 * a * b
    star = {8: 1, 6: A, 5: B, 3: C}

    def fvec(u, w, D):
        return {6: u, 5: w, 3: D + (y - 3 * b) * u + (x - 3 * a) * w}

    pair = lambda u, w: (u, w) if k % 2 == 0 else (w, u)
    if k < 2:
        u, w = pair(r, t)
        off = fvec(u, w, t * l)
        read = {i: s * (2 * r * star.get(i, 0) + l * off.get(i, 0)) for i in low}
    elif k < 4:
        u, w = pair(r, t * l)
        off = fvec(u, w, t)
        read = {i: s * (2 * r * l * star.get(i, 0) + off.get(i, 0)) for i in low}
    else:
        u, w = pair(r * t, l * t)
        off = fvec(u, w, t)
        u1, w1 = pair(r, l)
        ob = fvec(u1, w1, 1)
        read = {i: s * (2 * r * l * star.get(i, 0) + ob.get(i, 0)) for i in low}
    N = [
        0,
        n1,
        n2,
        q * H3 + j * C + off[3],
        n4,
        q * H5 + j * B + off[5],
        q * H6 + j * A + off[6],
        q * g,
        j,
        q * f,
        q * d,
        0,
        q,
    ]
    out = [
        sq(m, i) - sq(N, i) + (lam * N[i] if i < len(N) else 0) + read.get(i, 0)
        for i in slots
    ]
    return out


def testedge(k):
    point = [((i + 11) ** 5 + 17) * O for i in range(25)] + [Z, Z]
    out = edge(k, jetrow(point))
    mat = nmod_mat([[int(y[0]) for y in v.grad] for v in out], p)
    return int(mat.det()), mat.rank()


def run():
    global den
    for c in range(3):
        den = None
        wt, k, t, A, K = curve(c)
        assert k == 160 and K.degree() == k
        assert K.gcd(K.derivative()).is_one()
        if c == 2:
            assert not (K % t[15])
        den = K // t[15] if c == 2 else K
        assert den.degree() == (156 if c == 2 else 160)
        for i in (15, 23, 24, 25):
            assert den.gcd(t[i]).is_one()
        L = conormal(c, t, A)
        assert mul(L[5], L[6]) == K.derivative() % den
        g, h, det = pencil(L[:5])
        res = resultant(g, h)
        for value in (det, g[-1], h[-1], res):
            assert value.gcd(den).is_one()
        print(
            "F",
            c,
            "degree",
            den.degree(),
            "coefficients",
            [int(f[0]) for f in [K, L[5], det, g[-1], h[-1], res]],
        )
    den = None
    edges = [testedge(k) for k in range(6)]
    assert edges == [(d, 27) for d in (45265, 31379, 6950, 51374, 43316, 26873)]
    print("Edge determinants:", [v[0] for v in edges])


if __name__ == "__main__":
    run()
