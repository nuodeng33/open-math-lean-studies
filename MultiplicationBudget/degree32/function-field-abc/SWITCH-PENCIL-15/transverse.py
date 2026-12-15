"""Finite calculations for TRANSVERSE.md. Requires python-flint and NumPy."""
import contextlib
from pathlib import Path
import random
import runpy

import numpy as np
from flint import nmod_mat as Mat, nmod_poly as Poly

if not __debug__:
    raise RuntimeError("Run with assertions")

p = 998244353
W = [2, 3, 5, 2, 3, 6, 7, 9, 2, 3, 4, 4, 8, 10, 11, 12, 13, 14, 15, 16,
     4, 8, 12, 14, 15, 20, 24]
I = [0, 1, 2, 3, 4, 5, 6, 8]
with contextlib.redirect_stdout(None):
    file = Path(__file__).resolve().parents[1] / "J44AA" / "verify-joint-polar.py"
    aa = runpy.run_path(str(file))
T = aa["tags"]
assert T == [3, *range(5, 31)]
assert sum(32 - k for k in T) - sum(W) == 160
g, (D0,) = aa["values"]("A", aa["vs"][:-1])


def var(i):
    return tuple(int(i == j) for j in range(28))


mono = {var(-1): 0}
mono.update({var(i): i + 1 for i in range(27)})
code = []
terms = [[] for _ in range(729)]


def index(m):
    if m not in mono:
        i = next(i for i, z in enumerate(m) if z)
        rest = list(m)
        rest[i] -= 1
        code.append((i + 1, index(tuple(rest))))
        mono[m] = len(mono)
    return mono[m]


for i, j in enumerate(T):
    row = aa["c"](g, j)
    for l in range(27):
        for e, c in row.derivative(l).to_dict().items():
            assert e[-1] == 0 and c.denominator == 1
            assert sum(w * b for w, b in zip(W, e)) == 32 - j - W[l]
            terms[i * 27 + l].append((index(e), int(c)))
    assert row.derivative(26) == aa["c"](D0, j)

assert max(sum(abs(c) for i, c in t) for t in terms) <= 248
assert 9 * (p - 1)**2 < 2**63


def xforms():
    rng = random.Random(53163)
    return [[rng.randrange(1, p) for w in W] for _ in range(3)]


def iroot(a, inv):
    """Radix-two transform along the last axis, signed int64 throughout."""
    n = a.shape[-1]
    assert not n & (n - 1) and (p - 1) % n == 0
    b = np.arange(n)
    idx = np.zeros(n, dtype=int)
    while np.any(b):
        idx = 2 * idx + (b % 2)
        b //= 2
    x = a[..., idx].copy(order="C")
    assert 0 <= x.min() and x.max() < p and x.dtype == np.int64
    root = pow(3, (p - 1) // n, p)
    assert pow(root, n // 2, p) == p - 1
    if inv:
        root = pow(root, -1, p)
    size = 1
    while size < n:
        h = x.reshape((-1, n // size // 2, 2, size))
        d = np.array([pow(root, i * (n // size // 2), p) for i in range(size)],
                     dtype=np.int64)
        w = h[:, :, 1, :] * d % p
        h[:, :, 1, :] = (h[:, :, 0, :] - w) % p
        h[:, :, 0, :] = (h[:, :, 0, :] + w) % p
        size *= 2
    if inv:
        x = x * pow(n, -1, p) % p
    return x


def samples(plane, n):
    a, b, c = (np.array(v, dtype=np.int64)[:, None] for v in xforms())
    rt = pow(3, (p - 1) // n, p)
    powers = np.array([[pow(rt, i * w, p) for i in range(n)] for w in W],
                      dtype=np.int64)
    u = a + b * powers
    if plane:
        u = u[:, :, None] + (c * powers)[:, None, :]
    return (u % p).reshape((27, -1))


def mats(x):
    n = x.shape[-1]
    m = np.empty((len(mono), n), dtype=np.int64)
    m[0] = 1
    m[1:28] = x
    for idx, (i, j) in enumerate(code):
        m[28 + idx] = m[i] * m[j] % p
    a = np.empty((729, n), dtype=np.int64)
    for i, t in enumerate(terms):
        a[i] = sum(m[k] * c for k, c in t) % p
    return a.T


def step(A):
    # Adding 1 to s changes precisely three entries in its Jacobian.
    for row, i in [(0, 2), (1, 1), (2, 0)]:
        A[row, i] = A[row, i] + 1


def interpolate(y):
    n = y.shape[0]
    m = Mat([[pow(k, j, p) for j in range(n)] for k in range(n)], p).inv()
    a = np.array(m.tolist(), dtype=np.int64)
    b = np.zeros_like(y)
    # Each matrix product uses at most nine summands.
    for k in range(0, n, 9):
        b = (b + a[:, k:k+9] @ y[k:k+9]) % p
    return b


def plane_coeffs():
    grid = 256
    xx = samples(True, grid)
    out = np.empty((4, grid * grid), dtype=np.int64)
    for st in range(0, xx.shape[-1], 2048):
        a = mats(xx[:, st:st+2048]).tolist()
        for k, r in enumerate(a):
            A = Mat(27, 27, r, p)
            for j in range(4):
                out[j, st + k] = int(A.det())
                step(A)
    out = interpolate(out)
    q = xx[20]
    V = (xx[21] - q * xx[10]) % p
    iv = np.array([pow(int(v), -1, p) for v in q], dtype=np.int64)
    for j in range(1, 4):
        for _ in range(j):
            out[j] = out[j] * iv % p
    out[3] = out[3] * np.array([pow(int(v), -1, p) for v in V], dtype=np.int64) % p
    yy = iroot(iroot(out.reshape((4, grid, grid)), True).transpose(0, 2, 1), True)
    for J, d in zip(yy, (160, 132, 104, 68)):
        assert J[d, 0] and not any(J[k, max(0, d+1-k):].any() for k in range(grid))
    return yy


def eliminate(J, dj, F, df):
    n = 1
    while n <= dj * df:
        n *= 2

    def expand(f, deg):
        a = np.zeros((deg + 1, n), dtype=np.int64)
        a[:, :deg+1] = f[:deg+1, :deg+1]
        return iroot(a, False).T.tolist()

    v = np.array([int(Poly(a, p).resultant(Poly(b, p)))
                  for a, b in zip(expand(J, dj), expand(F, df))], dtype=np.int64)
    R = Poly(iroot(v, True).tolist(), p)
    assert R.degree() == dj * df
    return R


def check_plane():
    J = plane_coeffs()
    gcd = Poly([], p)
    for i, d in enumerate((132, 104, 68), start=1):
        R = eliminate(J[0], 160, J[i], d)
        gcd = gcd.gcd(R)
        print("degree, leading coefficient, running gcd",
              R.degree(), int(R.leading_coefficient()), gcd.degree(), flush=True)
    assert gcd.degree() == 326


def getcurve():
    # The curve is in the 26-dimensional base; s is still an indeterminate.
    x = samples(False, 256)
    x[-1] = 0
    out = np.empty((4, 256), dtype=np.int64)
    conf = np.empty((3, 2, 27, 256), dtype=np.int64)
    for k, r in enumerate(mats(x).tolist()):
        A = Mat(27, 27, r, p)
        for j in range(4):
            d = A.det()
            out[j, k] = int(d)
            if j < 3:
                conf[j, :, :, k] = [[int(d * b) for b in row]
                                     for row in A.inv().tolist()[:2]]
            step(A)
    J = iroot(interpolate(out), True)
    c = interpolate(conf.reshape((3, -1)))
    lam = iroot(c.reshape((3, 2, 27, 256)), True)
    for j, coef in enumerate(J):
        assert not coef[160-24*j+1:].any()
    for j, a in enumerate(lam):
        for r, row in enumerate(a):
            for i, w in enumerate(T):
                assert not row[129+W[r]+w-24*j:].any()
    return J, lam


def det_curve(lam, r):
    dd = 1098 + 8 * (W[r] - 2)
    lx = np.zeros((3, 27, 2048), dtype=np.int64)
    lx[:, :, :256] = lam[:, r, :, :]
    h = iroot(lx, False).transpose(2, 0, 1).tolist()
    arr = np.empty((17, 2048), dtype=np.int64)
    for k, (b, c, d) in enumerate(h):
        for j in range(17):
            L = dict(zip(T, [(v + j*w + j*j*t) % p for v, w, t in zip(b, c, d)]))
            H = Mat([[L.get(i + u, 0) for u in I] for i in I], p)
            arr[j, k] = int(H.det())
    b = iroot(interpolate(arr), True)
    for j, row in enumerate(b):
        assert not row[dd-24*j+1:].any()
    return b


def elim_s(J, F, dd):
    wt = 3 * dd + 16 * 160 - 24 * 3 * 16
    n = 8192

    def vals(x):
        return iroot(np.pad(x, ((0, 0), (0, n-x.shape[1]))), False).T.tolist()

    arr = []
    for a, b in zip(vals(J), vals(F)):
        assert a[-1] and b[-1]
        arr.append(int(Poly(a, p).resultant(Poly(b, p))))
    R = Poly(iroot(np.array(arr, dtype=np.int64), True).tolist(), p)
    assert R.degree() == wt
    return R


def at(poly, x, mod):
    y = Poly([], p)
    for a in reversed(poly):
        y = (y * x + a) % mod
    return y


def small_gcd(a, b, mod):
    """Euclidean algorithm in s over the entire residual ring."""
    def norm(v):
        while v and not v[-1]:
            v.pop()
        if not v:
            return v
        g, y, _ = v[-1].xgcd(mod)
        assert g.is_one()
        return [(w * y) % mod for w in v]

    a, b = norm(a), norm(b)
    while b:
        while len(a) >= len(b):
            c = a.pop()
            for k in range(1, len(b)):
                a[-k] = (a[-k] - c * b[-k-1]) % mod
        a, b = b, norm(a)
    return a


def ms(x):
    (A, B, chi, d, f, t6, t5, t3, a, b, nu, ga, z8, z6, z5, z4, z3, z2, z1,
     z0, q, j, n4, n2, n1, r, s) = x
    D = {8: 1, 6: A, 5: B, 3: chi}
    U = {12: 1, 10: d, 9: f, 7: chi + A*f + B*d - 2*A*B, 6: t6, 5: t5, 3: t3}
    m0 = {8: z8, 6: z6, 5: z5, 4: z4, 3: z3, 2: z2, 1: z1, 0: z0}

    def u(i):
        return U.get(i, 0) + nu * D.get(i, 0)

    M = [m0.get(i, 0) + ga * U.get(i, 0) + u(i-4) + a*u(i-2) + b*u(i-1)
         for i in range(17)]
    N = [q*U.get(i, 0) + j*D.get(i, 0) + {4: n4, 2: n2, 1: n1}.get(i, 0)
         for i in range(13)]
    return M, N


def check_curve():
    J, lam = getcurve()
    a, b, _ = xforms()
    x = [Poly([a[i]] + [0]*(w-1) + [b[i]], p) for i, w in enumerate(W)]
    q = x[20]
    V = x[21] - q*x[10]
    F = [det_curve(lam, r) for r in (0, 1)]
    R = [elim_s(J, h, 1098 + 8*r) for r, h in enumerate(F)]
    cubic = [Poly(row.tolist(), p) for row in J]
    lead = cubic[-1] // (q**3 * V)
    assert cubic[-1] == q**3 * V * lead and lead.degree() == 68
    assert (V * lead).gcd(q * cubic[2] * (V * lead).derivative()).is_one()
    fac = q**60 * V**18 * lead**2
    assert all(not r % fac for r in R)
    f = R[0].gcd(R[1]) // fac
    assert f.degree() == 2390 and f.gcd(f.derivative()).is_one()

    def inv(y):
        z, v, _ = y.xgcd(f)
        assert z.is_one(), ("nonunit", z.degree())
        return v % f

    for y in (q, V, lead):
        inv(y)
    dd, cc, bb, aa = cubic
    inv(bb**2 * cc**2 - 4 * (aa*cc**3 + bb**3*dd) - 27*aa**2*dd**2 + 18*aa*bb*cc*dd)
    u = small_gcd(cubic, [Poly(row.tolist(), p) for row in F[0]], f)
    assert len(u) == 2
    s = -u[0]
    x[-1] = s
    assert not at(cubic, s, f)
    L = {i: at([Poly(z.tolist(), p) for z in lam[:, 0, j, :]], s, f)
         for j, i in enumerate(T)}
    Z = Poly([], p)
    H = [[L.get(i+j, Z) for i in I] for j in I]
    A = [row.copy() for row in H]
    for j in range(7):
        k = next(k for k in range(j, 8) if A[k][j].gcd(f).is_one())
        A[j], A[k] = A[k], A[j]
        vi = inv(A[j][j])
        A[j] = [b * vi % f for b in A[j]]
        for k in range(8):
            if k != j:
                A[k] = [(z - y*A[k][j]) % f for z, y in zip(A[k], A[j])]
    assert not any(A[-1])
    e = {i: -A[k][-1] for k, i in enumerate(I[:-1])}
    e[8] = Poly([1], p)
    assert all(not sum((b * e[i] for i, b in zip(I, row)), Z) % f for row in H)
    M, N = ms(x)
    xx, yy, zz = M[14], M[13], M[11]
    alpha, beta = x[8], x[9]

    def Q(r, u, v, w):
        return (r * (2*w + yy*u + xx*v - (2*zz - xx*yy)*r) - 3*u*v) % f

    v = [q*q % f * t % f for t in
         [1, xx - 2*alpha, yy - 2*beta, zz - 2*alpha*yy - 2*beta*xx + 6*alpha*beta]]
    el = [e[k] for k in [8, 6, 5, 3]]
    assert not Q(*v)
    t = -(Q(*[j + k for j, k in zip(el, v)]) - Q(*el)) * inv(2*Q(*el)) % f
    inv(t)
    assert not Q(*[j + 2*t*k for j, k in zip(v, el)])
    M2 = [(a + t*e.get(i, Z)) % f for i, a in enumerate(M)]

    def sq(m, i):
        return sum((m[j]*m[i-j] for j in range(len(m)) if 0 <= i-j < len(m)), Z) % f

    a = [(sq(M2, i) - sq(M, i) + sq(N, i)) % f for i in range(25)]
    inv(a[24])
    b = [Z]*12 + [Poly([1], p)]
    fac = inv(2*a[24])
    for k in range(11, 0, -1):
        b[k] = (fac * (a[12+k] - a[24]*sq(b, 12+k))) % f
    assert not b[11]
    v = sum((b[i]*L.get(i, Z) for i in range(13)), Z) % f
    inv(v)
    print("resultant degrees", [r.degree() for r in R], "residual", f.degree())
    print("constant terms", [int(z[0]) for z in [f, s, t, a[24], v]], flush=True)


def check_V_zero():
    # Different modulus, using the triangular chart from SWITCH-ZERO-15.
    ex = runpy.run_path(str(file.parents[1] / "SWITCH-ZERO-15" / "extra.py"))
    P = ex["P"]
    _, x, mat, K = ex["data"](25)
    q, h = x[15], x[-1]
    v, rem = divmod(K, h**2)
    assert not rem and v.degree() == 112 and v.gcd(v.derivative()*q*h).is_one()
    P.den = v
    # Drop the M_0 column, normalize the last row coordinate to one.
    Bt = [[w % v for w in row[1:]] for row in mat]
    m = P.solve(P.transpose(Bt[:26]), [[-w] for w in Bt[-1]])
    lam = [w[0] for w in m[1]] + [P.O]
    assert all(not P.dot(row, lam) for row in P.transpose(mat))
    L = dict(zip(P.slots, lam))
    _, M, _, N, flag = ex["origin"](x)
    xx, yy, zz = M[14], M[13], M[11]
    a, b, w = x[17], x[18], x[22]
    e = {4: P.O, 2: a, 1: b}
    D = {8: P.O, 6: xx-2*a, 5: yy-2*b, 3: zz-2*a*yy-2*b*xx+6*a*b}
    gm = M[12] - a*(xx-a) - P.mul(x[16], P.inv(q))
    N0 = N.copy()
    N0[0] = -w * pow(2, -1, P.p)
    E = {**e, 0: gm}
    c = {k: 2*(q*M[k] - sum(t*N0[k-i] for i, t in E.items() if i <= k)) % v
         for k in P.low}
    bb = {k: -sum(t*E.get(k-i, P.Z) for i, t in E.items()) % v for k in P.low}
    y1, x1 = yy-3*b, xx-3*a

    def diff(U, i):
        return U[i] - U[8]*D[i]

    def lin(U):
        return diff(U, 3) - y1*diff(U, 6) - x1*diff(U, 5)

    def scale(i):
        return h if i == 0 else -1

    # B(t) = h D0 - c t - bb t^2.  Build flag and normal equations.
    F = [P.Z] * 5
    G = [P.Z] * 4
    seq = [flag, c, bb]
    for i, U in enumerate(seq):
        for j, R in enumerate(seq):
            F[i+j] += scale(i)*scale(j)*(U[8]*lin(R) - 2*diff(U, 6)*diff(R, 5))
        for k in [6, 5, 3]:
            y = scale(i)*diff(U, k)
            for j, row in enumerate([N, [e.get(z, P.Z) for z in range(13)]]):
                G[i+j] += y*sum(row[u]*L.get(u+k, P.Z) for u in range(13))
    F = [t % v for t in F]
    G = [t % v for t in G]
    assert not F[0] and F[1].gcd(v).degree() == 21
    lo = F[1].gcd(v)
    hi = v // lo
    H = [[L.get(i+j, P.Z) for i in P.W] for j in P.W]
    for i, t in enumerate((lo, hi)):
        P.den = t
        d = P.solve([[z % t for z in row[i:]] for row in H[i:]],
                    [[] for row in H[i:]])[0]
        assert d.gcd(t).is_one()
        print("V = 0 factor, minor", t.degree(), int(d[0]))
    assert not G[0] % hi and all(not L[k] % hi for k in P.low)
    res = P.resultant([z % hi for z in F[1:]], [z % hi for z in G[1:]])
    assert res.gcd(hi).is_one()
    print("V = 0 resultant", int(res[0]), flush=True)
    P.den = None


if __name__ == "__main__":
    check_V_zero()
    check_curve()
    check_plane()
