"""Recover a seven-product fold's readout plane by osculating equations.

All operations are over F_1009, upper rows are centered. Auxiliary wall series
use the core chart of wall_hessians. No data from inverses of nearby targets.
"""

import numpy as np
from flint import nmod_mat as Mat
from flint import nmod_poly as Poly

from inverse_jet import X as monomial
from inverse_jet import data, newpoint
from inverse_jet import mul as convolution
from wall_hessians import app

if not __debug__:
    raise RuntimeError("enable assertions")
p = 1009
step = 48
base = Poly([1], p)
eps = base.left_shift(step)


def unit(n):
    return np.eye(n, dtype=np.int64)


def mat(A):
    return Mat(A.tolist() if isinstance(A, np.ndarray) else A, p)


def arr(A):
    return np.array(A.tolist(), dtype=np.int64)


def inv(x):
    return pow(int(x), -1, p)


def multi(n, d):
    if n == 0:
        return [()]
    return [(j, *tail) for j in range(d + 1) for tail in multi(n - 1, d - j)]


def phi(z):
    return app(z, False)[0]


def block(f, k):
    return [int(f[j + step * k]) for j in range(43)]


def quad(z, d):
    return np.array(
        block(phi([x + eps * int(y) for x, y in zip(z, d)]), 2), dtype=np.int64
    )


def kernel(A):
    B, d = mat(A).nullspace()
    assert d == 1
    return arr(B)[:, 0]


def normal_test(J, k, n, V, H, beta):
    # J+eta*A+s(eta)*B on the readout plane, with eta the change in T.
    def readout_column(index):
        # Only the coefficient lists H,T are differentiated here.
        z = newpoint(43)
        z[38] = (z[38] + 222) % p
        z = [base * q for q in z]
        columns = []
        for i in range(43):
            hz = list(z)
            hz[i] += eps
            columns.append(block(app(hz, False)[1][index], 1))
        return np.array(columns, dtype=np.int64).T

    A, B = readout_column(0), readout_column(1)
    pivot = np.argmax(n > 0)
    C = J.T.copy()
    C[pivot] = unit(43)[3]
    invC = arr(mat(C).inv())
    ns = [k]
    steps = []
    for _ in range(2):
        residual = (
            ns[-1] @ A + sum(ns[-j - 2] @ B * b for j, b in enumerate(steps))
        ) % p
        coeff = -int(residual @ n) * inv(k @ B @ n) % p
        rhs = -(residual + k @ B * coeff) % p
        assert (rhs @ n) % p == 0
        rhs[pivot] = 0
        nj = invC @ rhs % p
        assert not nj[3] and not np.any(((nj @ J) + residual + k @ B * coeff) % p)
        steps.append(coeff)
        ns.append(nj)
    assert steps == [beta, 1004]
    W = (
        [monomial(i) for i in range(7)]
        + [convolution(H, monomial(i)) for i in range(7)]
        + [convolution(H, H), convolution(H, V[0]), convolution(V[0], V[0])]
    )

    def pad(a):
        return a + [0] * (43 - len(a))

    old = np.array([[pad(convolution(q, u)) for q in W] for u in V], dtype=np.int64)
    eq = old @ np.array(ns, dtype=np.int64).T % p
    ranks = [
        mat(eq[:, :, :i].transpose(0, 2, 1).reshape(6 * i, 17)).rank()
        for i in range(1, 4)
    ]
    print("readout curve", steps, "terminal ranks", ranks)
    assert ranks == [6, 12, 14]


def initial():
    raw = newpoint(43)
    raw[38] = (raw[38] + 222) % p
    out, _, H, T, V, _, _, _ = data(raw)
    z = [base * u for u in raw]
    assert [int(phi(z)[i]) for i in range(45)] == out
    J = np.array(
        [
            block(phi([x + eps * int(i == j) for i, x in enumerate(z)]), 1)
            for j in range(43)
        ],
        dtype=np.int64,
    ).T
    n = kernel(J)
    k = kernel(J.T)
    k = k * inv(k[3]) % p
    pivot = np.argmax(n > 0)
    n = n * inv(n[pivot]) % p
    Hn = quad(z, n)
    dJ = (
        np.array([quad(z, n + e) - Hn - quad(z, e) for e in unit(43)], dtype=np.int64).T
        % p
    )
    assert (k @ Hn) % p and (k @ dJ[:, 38]) % p
    # bordered equations Y{not 3}, Jacobian times n, normalization
    R = np.block([[J, np.zeros_like(J)], [dJ, J]])
    R[3] = unit(86)[43 + pivot]
    IR = arr(mat(R).inv())
    A, B = out[42], out[41]
    C = (out[39] * inv(4) - A * B * inv(6)) % p
    a, b, c, d = [
        int(w % p) for w in (7 * inv(3), k[6] - B * inv(3), k[5] - A * inv(3), C + k[8])
    ]
    assert (a * d - b * c) % p != 0
    # h(pencil parameter)=(a*s+c, s*(a*s+c), -b*s-d)
    Dom = np.array([[c, a, 0], [0, c, a], [-d, -b, 0]], dtype=np.int64) % p
    active = [8, 6, 5]
    # basis with columns high (m,u,v) and low (B8,B6,B5)
    dirs = np.zeros((43, 6), dtype=np.int64)
    for i, q in enumerate(unit(3)):
        m, x, y = map(int, q)
        w = int((-k[8] * m - k[6] * x - k[5] * y) % p)
        xy = (3 * w + B * x + A * y - 3 * C * m) * inv(7) % p
        dirs[[12, 10, 9, 7], i] = [
            m,
            (A * m - x) * inv(3) % p,
            (B * m - y) * inv(3) % p,
            (w + (B * x + A * y - 8 * xy) * inv(3)) % p,
        ]
        dirs[active[i], 3 + i] = 1
    dirs[3] = -(k @ dirs) % p
    u, v = H[6], H[5]
    lowH = np.array([1, u, v], dtype=np.int64)
    assert (a * u * v + b * u + c * v + d) % p == 0 and (k[:9] @ H) % p == 0
    top = dirs[:, :3] @ lowH % p
    assert all(top[i] == T[i] for i in [12, 10, 9, 7])
    beta = -int(k @ dJ[:, 37]) * inv(k @ dJ[:, 38]) % p
    lowT = (np.array(T)[active] + beta * lowH) % p
    Ctrue = np.r_[lowH, lowT]
    print("conic", a, b, c, d, "true hom. mark", Ctrue, "readout beta", beta)
    assert Ctrue.tolist() == [1, 2, 868, 631, 506, 359] and beta == 55
    normal_test(J, k, n, V, H, beta)
    return z, n, k, IR, dirs, Dom, Ctrue


# A dual number with polynomial entries. Truncation is only in the curve parameter.
class Dual:
    __slots__ = ("a", "b")

    def __init__(self, a, b):
        self.a = a
        self.b = b

    def __add__(x, y):
        return Dual(x.a + y.a, x.b + y.b) if isinstance(y, Dual) else Dual(x.a + y, x.b)

    __radd__ = __add__

    def __sub__(x, y):
        return Dual(x.a - y.a, x.b - y.b) if isinstance(y, Dual) else Dual(x.a - y, x.b)

    def __rsub__(x, y):
        return Dual(y - x.a, -x.b)

    def __mul__(x, y):
        if isinstance(y, Dual):
            return Dual(
                (x.a * y.a).truncate(288), (x.b * y.a + x.a * y.b).truncate(288)
            )
        return Dual((x.a * y).truncate(288), (x.b * y).truncate(288))

    __rmul__ = __mul__

    def __pow__(x, k):
        assert k == 2
        return x * x


def series(direction, Z, N, K, R):
    b = direction.copy()
    b[3] = 0
    v = R[:, :43] @ b % p
    z = [q + eps * int(v[i]) for i, q in enumerate(Z)]
    n = [base * int(q) + eps * int(v[i + 43]) for i, q in enumerate(N)]
    out = []
    for j in range(2, 6):
        vals = phi([Dual(a, d) for a, d in zip(z, n)])
        if j == 2:
            assert np.array_equal(block(vals.a, 1), direction) and not any(
                block(vals.b, 1)
            )
        A = block(vals.a, j)
        out.append(int(K @ A % p))
        if j == 5:
            break
        A[3] = 0
        v = -R @ (A + block(vals.b, j)) % p
        u = eps**j
        z = [q + u * int(v[i]) for i, q in enumerate(z)]
        n = [q + u * int(v[i + 43]) for i, q in enumerate(n)]
    return out


def evaluate(X, key):
    # Return all monomials, one row per point
    n, d = X.shape
    pw = [np.ones((n, d), dtype=np.int64)]
    for i in range(max(max(k) for k in key)):
        pw.append(pw[-1] * X % p)
    out = np.ones((n, len(key)), dtype=np.int64)
    key = np.array(key)
    for i in range(d):
        out = out * np.array(pw)[:, :, i][key[:, i], :].T % p
    return out


def forms():
    z, n, k, R, dirs, D, v = initial()
    grid = multi(5, 5)
    points = np.array([(1, *a) for a in grid], dtype=np.int64)
    val = np.array([series(dirs @ x % p, z, n, k, R) for x in points])
    L = arr(mat(evaluate(points[:, 1:], grid)).inv())
    co = L @ val % p
    allkey = []
    allval = []
    for j in range(2, 6):
        for idx, alpha in enumerate(grid):
            a = int(co[idx, j - 2])
            if a:
                assert j >= sum(alpha)
                allkey.append((j - sum(alpha), *alpha))
                allval.append([a * int(j == t) for t in range(2, 6)])
    allval = np.array(allval, dtype=np.int64)

    def f(U):
        return evaluate(np.array(U, dtype=np.int64), allkey) @ allval % p

    check = np.array([v, *unit(6), [9, 27, 33, 11, 19, 54]])
    assert np.array_equal(
        f(check), np.array([series(dirs @ w % p, z, n, k, R) for w in check])
    )
    a = unit(6)
    H = f(a)[..., 0]
    Hess = (f([u + w for u in a for w in a])[:, 0].reshape(6, 6) - H - H[:, None]) % p
    low = np.r_[v[:3] * 0, v[:3]]
    assert f([v])[0].tolist() == [0, 0, 451, 23]
    assert f([low])[0, 0] == 779 and int(mat(Hess[3:, 3:]).det()) == 544
    assert not (v @ Hess @ low) % p
    print(
        "true jet",
        f([v]),
        "Hess rank",
        mat(Hess).rank(),
        "low det",
        mat(Hess[3:, 3:]).det(),
    )
    print(
        "pairing", v @ Hess[:, 3:] % p, f([np.r_[np.zeros(3, dtype=np.int64), v[:3]]])
    )
    return f, D, Hess, v


def rows():
    f, D, Hess, V = forms()
    A = arr(mat(Hess[3:, 3:]).inv())
    B = A @ arr(mat(D.T).inv()) % p
    U = -A @ Hess[3:, :3] % p
    # 19 parameter values, each 56 points in (x,y,d)
    xg = multi(3, 5)
    J = arr(mat(evaluate(np.array(xg), xg)).inv())
    gridpoints = []
    for t in range(19):
        h = D @ [1, t, t * t] % p
        s = B @ [-t, 1, 0] % p
        q = B @ [0, -t, 1] % p
        mu = U @ h % p
        old = np.r_[h * 0, h]
        b0 = np.r_[h, mu]
        assert not (old @ Hess @ b0) % p
        assert not ((h @ Hess[3:, 3:]) @ s) % p and not ((h @ Hess[3:, 3:]) @ q) % p
        gridpoints.extend(
            [np.r_[h, (mu + x * s + y * q + d * h) % p] for x, y, d in xg]
        )
    vs = f(gridpoints).reshape(19, len(xg), 4)
    pol = J @ vs % p
    for j in range(2, 6):
        for i, a in enumerate(xg):
            if sum(a) > j:
                assert not np.any(pol[:, i, j - 2])

    def val(j, d):
        return {
            (a, b): pol[:, i, j - 2]
            for i, (a, b, c) in enumerate(xg)
            if c == d and a + b <= j - d
        }

    def mult(*fs):
        d = fs[0]
        for z in fs[1:]:
            s = {}
            for (a, b), u in d.items():
                for (i, j), v in z.items():
                    k = a + i, b + j
                    s[k] = s.get(k, 0) + u * v
            d = {k: t % p for k, t in s.items()}
        return d

    def add(*ms):
        s = {}
        for c, q in ms:
            for k, t in q.items():
                s[k] = s.get(k, 0) + c * t
        return {k: t % p for k, t in s.items()}

    assert not any(np.any(a) for a in val(2, 1).values())
    C = val(3, 1)
    M = val(2, 2)
    mats = [
        val(2, 0),
        val(3, 0),
        add((4, mult(M, val(4, 0))), (-1, mult(C, C))),
        add(
            (4, mult(M, M, val(5, 0))),
            (-2, mult(M, C, val(4, 1))),
            (1, mult(C, C, val(3, 2))),
        ),
    ]
    maxd = [4, 6, 12, 18]
    iv = arr(mat(evaluate(np.arange(19)[:, None], [(k,) for k in range(19)])).inv())
    co = {}
    for j, m in enumerate(mats):
        for (a, b), v in m.items():
            w = iv @ v % p
            assert not np.any(w[maxd[j] - a - b + 1 :])
            co[j, a, b] = w
    print("co lengths", len(co))
    return co, V


def matrix_pol(co, N):
    cols = multi(2, N)
    inds = {x: i for i, x in enumerate(cols)}
    r = []
    w = []
    for j in range(4):
        for x, y in multi(2, N - 2 - j):
            block = np.zeros((len(cols), 19), dtype=np.int64)
            for a, b in multi(2, j + 2):
                block[inds[a + x, b + y]] = co[j, a, b]
            r.append(block)
            w.append([4, 6, 12, 18][j] + x + y)
    r = np.array(r)
    c = [-a - b for a, b in cols]
    degrees = np.array(w)[:, None] + np.array(c)[None, :]
    bad = (degrees > 18) | (degrees < 0)
    assert not np.any(r[bad])
    degrees[bad] = 0
    inf = np.take_along_axis(r, degrees[:, :, None], axis=2)[:, :, 0]
    return r, w, c, inf


def ipoly(vec):
    # coefficients via forward differences
    f = Poly([], p)
    q = Poly([1], p)
    i = 0
    while len(vec):
        f += q * int(vec[0])
        q = q * Poly([-i, 1], p) * inv(i + 1)
        vec = np.diff(vec) % p
        i += 1
    return f


def classify(N):
    co, V = rows()
    r, w, c, inf = matrix_pol(co, N)
    print("shapes", r.shape, "n infinity", mat(inf).rank())
    t0 = V[1]
    pw = np.array([pow(int(t0), j, p) for j in range(19)])
    D = r @ pw % p
    print("true rank", mat(D).rank())
    K, d = mat(D).nullspace()
    assert int(t0) == 2 and d == 1 and int(K[0, 0]) != 0
    assert r.shape == (52, 36, 19)
    minors = [
        list(range(30)) + list(range(36, 42)),
        [
            0,
            46,
            50,
            1,
            10,
            39,
            26,
            51,
            5,
            47,
            48,
            8,
            29,
            20,
            32,
            34,
            7,
            31,
            21,
            41,
            44,
            15,
            33,
            6,
            37,
            11,
            12,
            14,
            38,
            42,
            2,
            40,
            23,
            36,
            18,
            9,
        ],
    ]
    pol = []
    for I, expected in zip(minors, [(141, 76), (214, 33)], strict=True):
        top = int(mat(inf[I]).det())
        bound = sum(c) + sum(w[i] for i in I)
        assert (bound, top) == expected and bound < p
        vals = np.array(
            [[pow(l, j, p) for j in range(19)] for l in range(bound + 1)],
            dtype=np.int64,
        )
        batch = (vals @ r[I].reshape(-1, 19).T % p).reshape(bound + 1, len(c), len(c))
        F = ipoly(np.array([int(mat(A).det()) for A in batch]))
        assert F.degree() == bound and int(F[bound]) == top
        assert int(F(2)) == 0
        print("degree, leading coefficient", bound, top)
        pol.append(F)
    g = pol[0].gcd(pol[1])
    assert g == Poly([p - 2, 1], p)
    print("gcd", g)


if __name__ == "__main__":
    classify(7)
    print("PASS")
