"""One sparse rank proves generic degree-44 recovery with six real choices.

Run with numpy, scipy and python-flint. No floating-point linear algebra.
See SIX-CHOICES.md for the weights, support and characteristic-zero proof.
"""

import json
from pathlib import Path

import numpy as np
from flint import nmod_poly
from scipy.sparse import csr_matrix

from inverse_jet import P, data, mul, newpoint

WEIGHTS = (8, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20)
DEGREES = (17, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41)
CUT = 95


def variable(j):
    return 1 << (4 * j)


def degree(m):
    return sum(w * ((m >> (4 * i)) & 15) for i, w in enumerate(WEIGHTS))


def mons(weight, start=0):
    yield 0
    for j in range(start, len(WEIGHTS)):
        v = WEIGHTS[j]
        if v <= weight:
            for m in mons(weight - v, j):
                yield variable(j) + m


def support(d):
    h = variable(3)
    absent = {
        17: {h},
        25: {h + variable(j) for j in range(3)} | {variable(10)},
        26: {2 * h},
        27: {2 * h},
        29: {2 * h},
        38: {3 * h},
        39: {3 * h},
        41: {3 * h},
    }
    return [m for m in mons(d) if degree(m) != d - 1 and m not in absent.get(d, set())]


def add(a, b, scale=1):
    ans = a.copy()
    for k, v in b.items():
        x = (ans.get(k, 0) + scale * v) % P
        if x:
            ans[k] = x
        else:
            ans.pop(k, None)
    return ans


def times(a, b):
    if len(a) > len(b):
        a, b = b, a
    ans = {}
    for i, x in a.items():
        for j, y in b.items():
            ans[i + j] = ans.get(i + j, 0) + x * y
    return {k: v % P for k, v in ans.items() if v % P}


def constant(t):
    return {0: t} if t else {}


def residuals():
    # True G as affine origin at the witness. The 11 variables are
    # perturbations, not coordinates in the full seven-product source.
    Y, L, H, T, V, F, G, _ = data(newpoint(43, seed=3))
    h = H[3] - H[6] * L[1] - H[5] * L[2] + 2 * L[1] * L[2]
    assert h % P and G[20] == 1 and F[24] == 1
    cols = [[0] * j + H for j in (4, 2, 1, 0)] + [
        [0] * j + [1] for j in range(6, -1, -1)
    ]
    g = list(map(constant, G))
    for i, column in enumerate(cols):
        for k, x in enumerate(column):
            if x:
                g[k][variable(i)] = x
    y = list(map(constant, Y))
    f = [None] * 25
    for j in range(24, -1, -1):
        f[j] = y[j + 20]
        for i in range(21):
            y[j + i] = add(y[j + i], times(f[j], g[i]), -1)
    assert all(not r for r in y[20:])
    for base in [mul(T, T), mul(T, H), mul(H, H)] + [
        [0] * j + H for j in range(6, -1, -1)
    ]:
        t = f[len(base) - 1]
        for i, a in enumerate(base):
            f[i] = add(f[i], t, -a)
    assert all(not r for r in f[8:])
    for base in V:
        t = y[len(base) - 1]
        for i, a in enumerate(base):
            y[i] = add(y[i], t, -a)
    R = [f[7]] + [y[44 - d] for d in DEGREES[1:]]
    assert not any(0 in f for f in R)
    return R


def matrix():
    removed = set(
        json.loads(
            Path(__file__).with_name("six-choices-omit.json").read_text(encoding="utf8")
        )
    )
    all_mons = set(mons(CUT))
    assert len(removed) == 505 and removed <= all_mons
    kept = sorted(all_mons - removed, key=lambda m: (degree(m), m))
    assert all(m + q in removed for m in removed for q in mons(CUT - degree(m)))
    assert kept[0] == 0 and all(variable(j) in kept for j in range(11))
    idx = {m: i - 1 for i, m in enumerate(kept)}
    values, cols, ptr = [], [], [0]
    for d, r in zip(DEGREES, residuals(), strict=True):
        sup = support(d)
        assert set(r) <= set(sup)
        for v in mons(CUT - d):
            if any(k + v in removed for k in sup):
                continue
            for k, x in r.items():
                values.append(x)
                cols.append(idx[k + v])
            ptr.append(len(values))
    # Constant column omitted. It vanishes at this witness.
    A = csr_matrix(
        (np.array(values, dtype=np.int32), cols, ptr),
        shape=(len(ptr) - 1, len(kept) - 1),
    )
    assert A.shape == (31131, 19420) and A.nnz == 1518787
    return A


def moments(A):
    m, n = A.shape
    B = A.T.tocsr()
    assert A.dtype == B.dtype == np.int32
    assert int(A.data.max()) < P and int(A.data.min()) >= 0
    width = max(int(np.diff(q.indptr).max()) for q in [A, B])
    assert width * (P - 1) ** 2 < 2**31 and n * (P - 1) ** 2 < 2**63
    print("matrix", A.shape, "entries", A.nnz, "max dot length", width, flush=True)
    seed = 2

    def choose(k):
        nonlocal seed
        v = []
        for _ in range(k):
            seed = seed * 48271 % 2147483647
            v.append(1 + seed % (P - 1))
        return np.array(v, dtype=np.int32)

    d, e, c, x = choose(n), choose(m), choose(n).astype(np.int64), choose(n)
    S = np.zeros(2 * n, dtype=np.int64)
    for i in range(2 * n):
        x = (B @ (((A @ (x * d % P)) % P) * e % P)) % P
        S[i] = (c @ x) % P
    print("moments", len(S), S[:5].tolist(), S[-5:].tolist())
    return S


def propose(y):
    # Only a candidate denominator. Its correctness is checked separately.
    n = len(y) // 2
    q = np.zeros(2 * n + 1, dtype=np.int64)
    q[0] = 1
    old = q.copy()
    d = 0
    last = 1
    for i in range(len(y)):
        a = int(q[: d + 1] @ y[i - d : i + 1][::-1]) % P
        if not a:
            last += 1
            continue
        if 2 * d <= i:
            h = q.copy()
            q[last : i + 2] -= old[: i + 2 - last] * a
            q[last : i + 2] %= P
            old = h * pow(a, -1, P) % P
            d = i + 1 - d
            last = 1
        else:
            q[last : i + 2] -= old[: i + 2 - last] * a
            q[last : i + 2] %= P
            last += 1
    return q[: d + 1].tolist()


def prove(S):
    n = len(S) // 2
    c = nmod_poly(propose(S), P)
    a = nmod_poly(S.tolist(), P)
    b = (c * a).truncate(2 * n)
    assert int(c[0]) == 1 and c.degree() == n and b.degree() < n and c.gcd(b).is_one()
    print("denominator", c.degree(), "numerator", b.degree(), "gcd 1")
    print("full column rank", n)
    print("PASS")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    prove(moments(matrix()))
