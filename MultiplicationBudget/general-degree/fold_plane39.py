"""Recover the readout plane of a general horizontal fold modulo 65537.

Independent algorithm. Interpolate output polynomials from 57 ordinary
values of X, invert 54 output coordinates keeping one input parameter,
and take the stationary value of the resulting bivariate Taylor series.
Only the base seed is used from critical_39.py.
"""

import numpy as np
from flint import nmod_mat as Mat
from flint import nmod_poly as Poly

if not __debug__:
    raise RuntimeError("assertions must be enabled")
p = 65537


def mat(a):
    return Mat(a.tolist(), p)


def invmat(a):
    return np.asarray(mat(a).inv().tolist(), dtype=np.int64)


def inv(s):
    return pow(int(s), -1, p)


def null(a):
    b, n = mat(a).nullspace()
    assert n == 1
    return np.asarray(b.tolist(), dtype=np.int64)[:, 0]


def table(d):
    return [(a, n - a) for n in range(d + 1) for a in range(n + 1)]


def grid(k, n):
    if k == 0:
        return [()]
    return [(i, *v) for i in range(n + 1) for v in grid(k - 1, n - i)]


def powers(xs, degree):
    out = np.ones((len(xs), degree + 1), dtype=np.int64)
    for i in range(1, degree + 1):
        out[:, i] = out[:, i - 1] * xs % p
    return out


def evmatrix(points, indices):
    out = np.ones((len(points), len(indices)), dtype=np.int64)
    keys = np.array(indices)
    for i, x in enumerate(points.T):
        out = out * powers(x, int(np.max(keys[:, i])))[:, keys[:, i]] % p
    return out


xs = np.arange(57, dtype=np.int64)
px = powers(xs, 56).T.copy()
to_coeff = invmat(px)
v55 = to_coeff[:, :55]
from critical_39 import a as base_seed

z0 = base_seed[:] + [0] * 4
z0[48], z0[50] = 0, 53596
z0 = np.array(z0, dtype=np.int64)


def chart(Z, keys):
    # A batch of bivariate series. Coefficients are ordinary modular
    # values at X=0,...,56, not packed coefficients of a third variable.
    index = {k: i for i, k in enumerate(keys)}
    pairs = [
        [(index[i, j], index[a - i, b - j]) for i in range(a + 1) for j in range(b + 1)]
        for a, b in keys
    ]
    n = Z.shape[1]

    def mon(d):
        v = np.zeros((len(keys), n, 57), dtype=np.int64)
        v[0] = px[d]
        return v

    def mul(u, v):
        out = np.empty((len(keys), n, 57), dtype=np.int64)
        for k, ab in enumerate(pairs):
            i, j = ab[0]
            block = u[i] * v[j]
            for i, j in ab[1:]:
                block += u[i] * v[j]
            out[k] = block % p
        return out

    def lin(j, basis):
        return sum(mul(Z[:, :, i, None], u) for i, u in enumerate(basis, j)) % p

    def square(u):
        return mul(u, u)

    one, X, S, Q = [mon(d) for d in [0, 1, 2, 4]]
    H = (mon(8) + lin(2, [mon(6), mon(5), mon(6) * 0, mon(3)])) % p
    cross = mul(Z[:, :, 2, None], Z[:, :, 1, None]) + mul(
        Z[:, :, 3, None], Z[:, :, 0, None]
    )
    T = (
        mon(12)
        + lin(0, [mon(10), mon(9), mon(10), mon(9), mon(6), mon(7), mon(5), mon(3)])
        + mul(cross, mon(7))
    ) % p
    low = [H, Q, S, X]
    W = [T, *low, one]
    M = (T + lin(8, low)) % p
    R = (H + lin(12, low[1:])) % p
    N = lin(15, low)
    K = lin(19, low)
    P = (square(M) - square(N) + mul(Z[:, :, 23, None], square(R) - square(K))) % p
    G = (mul(M, R) - mul(N, K)) % p
    final = (mul(P + lin(24, [G, *W]), G + lin(31, W)) + lin(37, W)) % p
    D = (T + lin(43, W[1:])) % p
    return (mul(final, D) + lin(48, [P, G, H, one, X, S, Q])) % p


def start():
    Z = np.array([np.tile(z0, (55, 1)), np.eye(55, dtype=np.int64)])
    val = chart(Z, [(0, 0), (1, 0)])
    out = val[0, 0] @ to_coeff % p
    assert out[56] == 1 and out[55] == 0
    J = (val[1] @ v55 % p).T
    k = null(J.T)
    k = k * inv(k[3]) % p
    n = null(J)
    j = int(np.flatnonzero(n)[-1])
    n = n * inv(n[j]) % p
    rr = np.arange(55) != 3
    cc = np.arange(55) != j
    solve = np.zeros((55, 55), dtype=np.int64)
    solve[np.ix_(cc, rr)] = invmat(J[rr][:, cc])
    basis = np.vstack(
        [n, n + np.eye(55, dtype=np.int64)[42], n + np.eye(55, dtype=np.int64)[50]]
    )
    Z = np.array([np.tile(z0, (3, 1)), basis, np.zeros_like(basis)])
    curv = chart(Z, [(0, 0), (1, 0), (2, 0)])[2] @ v55 % p @ k % p
    assert curv[0] and curv[2] != curv[0]
    beta = (int(curv[0] - curv[1]) * inv(curv[2] - curv[0])) % p
    A, B = map(int, out[54:52:-1])
    C = (int(out[51]) * inv(5) - 3 * A * B * inv(20)) % p
    a, b, c, d = [
        int(x % p) for x in (9 * inv(4), k[6] - B * inv(4), k[5] - A * inv(4), k[8] + C)
    ]
    D = np.array([[c, a, 0], [0, c, a], [-d, -b, 0]], dtype=np.int64) % p
    assert mat(D).rank() == 3
    dirs = np.zeros((6, 55), dtype=np.int64)
    for j, (m, x, y) in enumerate(np.eye(3, dtype=np.int64)):
        w = -(m * k[8] + x * k[6] + y * k[5]) % p
        xy = (4 * w + B * x + A * y - 4 * C * m) * inv(9) % p
        dirs[j, [12, 10, 9, 7]] = [
            m,
            (A * m - x) * inv(4) % p,
            (B * m - y) * inv(4) % p,
            (w + (B * x + A * y - 10 * xy) * inv(4)) % p,
        ]
        dirs[j + 3, [8, 6, 5][j]] = 1
    dirs[:, 3] = -(dirs @ k) % p
    H = (px[8] + z0[[2, 3, 5]] @ px[[6, 5, 3]]) % p
    T = (
        px[12]
        + z0[:8] @ px[[10, 9, 10, 9, 6, 7, 5, 3]]
        + (z0[2] * z0[1] + z0[3] * z0[0]) * px[7]
    ) % p
    beta = (beta + z0[43]) % p
    H = H @ v55 % p
    T = T @ v55 % p
    truth = np.r_[H[[8, 6, 5]], (T + beta * H)[[8, 6, 5]] % p]
    assert not np.any((truth @ dirs - T - beta * H)[[12, 10, 9, 8, 7, 6, 5, 3]] % p)
    assert (a * truth[1] * truth[2] + b * truth[1] + c * truth[2] + d) % p == 0
    print("conic", a, b, c, d, "beta", beta, "true", truth.tolist(), flush=True)
    return n, k, solve, D, dirs, truth


def jet(directions, setup):
    n, k, solve, *_ = setup
    count = len(directions)
    keys = table(5)
    S = np.zeros((len(keys), count, 55), dtype=np.int64)
    S[0] = z0
    S[1] = n
    S[2] = directions @ solve.T % p
    # Keep one input variable free along the kernel. Successively solve
    # all other inputs by the fixed 54 by 54 inverse. Coefficients in
    # degree 5 need only be projected on k.
    q = np.zeros((6, 6, count), dtype=np.int64)
    for degree in range(2, 6):
        i = degree * (degree + 1) // 2
        j = i + degree + 1
        result = chart(S[:j], keys[:j])[i:] @ v55 % p
        if degree < 5:
            S[i:j] = -result @ solve.T % p
        for m in range(degree + 1):
            q[m, degree - m] = result[m] @ k % p
    # g(t,w)=sum q[a,b] t^a w^b. Solve g_w=0 for w(t).
    r = np.zeros((6, 6, count), dtype=np.int64)
    r[0, 0] = 1
    assert np.all(q[0, 2] == q[0, 2, 0]) and q[0, 2, 0]
    scale = inv(2 * q[0, 2, 0])
    for term in range(1, 6):
        for j in range(2, term + 1):
            r[j, term] = sum(r[1, i] * r[j - 1, term - i] for i in range(1, term)) % p
        if term <= 4:
            known = sum(
                b * q[a, b] * r[b - 1, term - a]
                for a in range(term + 1)
                for b in range(1, 6 - a)
            )
            r[1, term] = -scale * (known % p) % p
    out = np.empty((count, 4), dtype=np.int64)
    for j in range(2, 6):
        out[:, j - 2] = (
            sum(q[a, b] * r[b, j - a] for a in range(j + 1) for b in range(j - a + 1))
            % p
        )
    return out


def projected(setup):
    _, _, _, D, dirs, truth = setup
    E = np.eye(6, dtype=np.int64)
    tests = np.vstack([truth, E, np.array([u + v for u in E for v in E])])
    vals = jet(tests @ dirs % p, setup)
    q = vals[1:7, 0]
    Hess = (vals[7:, 0].reshape(6, 6) - q - q[:, None]) % p
    low = Hess[3:, 3:]
    print(
        "Hess rank, low determinant", mat(Hess).rank(), int(mat(low).det()), flush=True
    )
    print("true jets", vals[0].tolist(), flush=True)
    assert mat(Hess).rank() == 6 and int(mat(low).det()) == 38876
    HH = truth[:3] @ low % p @ truth[:3] % p
    print("Second derivative on H", HH)
    assert HH
    assert not np.any(vals[0, :2])
    assert not (truth @ Hess[:, 3:] @ truth[:3]) % p
    # D^T low takes the two chosen vectors to the syzygies of (1,t,t^2).
    Hstar = invmat(D.T @ low % p)
    U = -invmat(low) @ Hess[3:, :3] % p

    def plane(t):
        h = D @ np.array([1, t, t * t]) % p
        mu = U @ h % p
        a = Hstar @ np.array([-t, 1, 0]) % p
        b = Hstar @ np.array([0, -t, 1]) % p
        assert not (h @ low @ a) % p and not (h @ low @ b) % p
        return h, mu, a, b

    # Interpolate in the scalar displacement d first, then in x,y.
    # Each point goes directly through the 54-coordinate jet inversion.
    ts = np.arange(19, dtype=np.int64)
    xy = np.array(grid(2, 5), dtype=np.int64)
    M = invmat(powers(np.arange(6, dtype=np.int64), 5))
    A = invmat(evmatrix(xy, xy))
    forms = np.empty((19, 4, len(xy)), dtype=np.int64)
    for i, t in enumerate(ts):
        h, mu, a, b = plane(t)
        di = np.array(
            [
                np.r_[h, (mu + x * a + y * b + d * h) % p]
                for x, y in xy
                for d in range(6)
            ]
        )
        raw = jet(di @ dirs % p, setup).reshape(-1, 6, 4)
        val = (M @ raw) % p
        assert not np.any(val[:, 1, 0])
        for j in range(2, 6):
            assert not np.any(val[:, j + 1 :, j - 2])
        G = val[:, 0, :].copy()
        m = val[:, 2, 0]
        c = val[:, 1, 1]
        G[:, 2] = (4 * m * val[:, 0, 2] - c * c) % p
        G[:, 3] = (
            4 * m * m * val[:, 0, 3] - 2 * m * c * val[:, 1, 2] + c * c * val[:, 2, 1]
        ) % p
        forms[i] = (A @ G % p).T
    tcoeff = invmat(powers(ts, 18)) @ forms.reshape(19, -1) % p
    tcoeff = tcoeff.T.reshape(4, len(xy), 19)
    t0 = int(truth[1])
    h, mu, a, b = plane(t0)
    assert not np.any((h - h[0] * truth[:3]) % p)
    rhs = (h[0] * truth[3:] - mu) % p
    rr, rank = mat(np.column_stack((a, b, rhs))).rref()
    assert rank == 2 and int(rr[0, 0]) == int(rr[1, 1]) == 1
    xytrue = np.array([[int(rr[0, 2]), int(rr[1, 2])]])
    print("projective low point", xytrue.tolist(), flush=True)
    rows = []
    degrees = []
    cols = grid(2, 7)
    invcols = {q: i for i, q in enumerate(cols)}
    for j, deg in enumerate([4, 6, 12, 18]):
        for i, (a, b) in enumerate(xy):
            if a + b > j + 2:
                assert not np.any(tcoeff[j, i])
            else:
                assert not np.any(tcoeff[j, i, deg - a - b + 1 :])
        for a, b in grid(2, 7 - j - 2):
            row = np.zeros((36, 19), dtype=np.int64)
            for i, (s, t) in enumerate(xy):
                if s + t <= j + 2:
                    row[invcols[a + s, b + t]] = tcoeff[j, i]
            rows.append(row)
            degrees.append(deg + a + b)
    rows = np.asarray(rows)
    assert rows.shape == (52, 36, 19)
    coldeg = np.array([a + b for a, b in cols])
    M0 = rows @ powers(np.array([t0]), 18).T[:, 0] % p
    assert mat(M0).rank() == 35
    assert not np.any(M0 @ evmatrix(xytrue, cols).T % p)
    return rows, np.array(degrees), coldeg, t0


def fourier_dets(rows, wt, ct, T):
    # All 256-th roots of unity in the prime field.
    order = 256
    gen = next(
        g
        for g in range(2, p)
        if pow(g, order, p) == 1 and all(pow(g, order // d, p) != 1 for d in (2,))
    )
    points = np.array([pow(gen, j, p) for j in range(order)])
    transform = powers(points, order - 1)
    assert np.array_equal(
        transform[(-np.arange(order)) % order] @ transform % p,
        order * np.eye(order, dtype=np.int64),
    )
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
    polynomials = []
    for ids in minors:
        assert len(set(ids)) == 36
        bound = int(wt[ids].sum() - ct.sum())
        assert bound < order
        vals = (transform[:, :19] @ rows[ids].reshape(-1, 19).T % p).reshape(
            order, 36, 36
        )
        dets = np.array([int(mat(v).det()) for v in vals], dtype=np.int64)
        coeff = transform[(-np.arange(order)) % order] @ dets * inv(order) % p
        assert not np.any(coeff[bound + 1 :]) and coeff[bound]
        top = np.zeros((36, 36), dtype=np.int64)
        for i, r in enumerate(ids):
            for j, d in enumerate(ct):
                e = wt[r] - d
                if 0 <= e <= 18:
                    top[i, j] = rows[r, j, e]
                else:
                    assert not np.any(rows[r, j])
        assert int(mat(top).det()) == coeff[bound]
        print("minor", bound, "leading", int(coeff[bound]), "at zero", int(coeff[0]))
        polynomials.append(Poly(coeff.tolist(), p))
    common = polynomials[0].gcd(polynomials[1])
    assert common == Poly([-T, 1], p)
    print("common divisor", common, "true rank 35, infinity rank 36")
    print("PASS")


if __name__ == "__main__":
    fourier_dets(*projected(start()))
