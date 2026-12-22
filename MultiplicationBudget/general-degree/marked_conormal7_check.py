"""Check the polar data, the quartic assembly and both vectors at a second point."""

from itertools import combinations
from itertools import combinations_with_replacement as cwr

import numpy as np

from inverse_jet import data as verify
from inverse_jet import newpoint
from marked_conormal7 import INT, P, equations, jets, left, mat, null, pairing, polar


def check(n):
    z = newpoint(43, n)
    Y, L, H, F, G, E = polar(z)
    check = verify(z)
    for pol, index in zip((Y, L, H, F, G), (0, 1, 2, 5, 6), strict=True):
        assert [int(pol[i]) for i in range(len(check[index]))] == check[index]
    K, II = jets(z)
    W, W2, basis = pairing(K, H, F, E, G)
    mat0 = equations(K, II, W, W2, basis)
    pairs = list(combinations(range(12), 2))
    rows = [(i, j, k, l) for i, j in pairs for k, l in pairs if i <= k and j <= l]
    monoms = list(cwr(range(9), 4)) + list(cwr(range(9), 2))

    def lift(s, t, theta):
        out = []
        for I in monoms:
            val = int(np.prod(t[list(I)])) % P
            if len(I) == 2:
                val = val * theta % P
            d = sum(1 + int(i >= 6) for i in I)
            out.extend([val * pow(int(s), j, P) % P for j in range(d + 1)])
        return np.array(out, dtype=INT)

    R = np.random.default_rng(n)
    for _ in range(5):
        s = int(R.integers(P))
        t = R.integers(P, size=9)
        theta = int(R.integers(P))
        r0, Z0 = basis(s)
        r = r0 @ t % P
        Z = Z0 @ t % P
        B = np.array([c.T @ Z % P for c in W])
        k = (K[0] + s * K[1]) % P
        HT = (II[0] + s * II[1]) % P
        q = (B @ HT % P @ B.T % P - theta * (W2 @ k % P)) % P
        b = np.eye(12, dtype=INT)
        ev = [
            int((r[i] * b[j] - r[j] * b[i]) @ q @ (r[u] * b[v] - r[v] * b[u]))
            for i, j, u, v in rows
        ]
        test = np.array(ev, dtype=INT) % P
        assert np.array_equal(mat0 @ lift(s, t, theta) % P, np.r_[test, s * test % P])
    print(
        "independent raw polar output and direct quartic evaluations passed",
        n,
        flush=True,
    )
    lifts = []
    for root in [a for a in range(P) if a * a % P == z[23]]:
        beta = (z[24] - 2 * root) % P
        Z = np.array([*[beta * int(G[j]) % P for j in range(19)], beta, 1])
        A = np.stack([W @ k % P for k in K])
        normal = null((A @ Z % P).T)
        assert normal.shape == (2, 1)
        s = int(normal[1, 0]) * pow(int(normal[0, 0]), -1, P) % P
        _, Z0 = basis(s)
        t = left(Z0) @ Z % P
        assert np.array_equal(Z0 @ t % P, Z)
        y = lift(s, t, 2 * beta)
        assert not (mat0 @ y % P).any()
        lifts.append(y)
        print("verified full lifted vector", root, beta, "at", s, flush=True)
    if n == 2:
        assert len(lifts) == 2
    if lifts:
        assert mat(np.array(lifts)).rank() == 2
        r = mat(mat0).rank()
        assert r == 3298
        print("extra point rank", r, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    check(3)
    check(2)
