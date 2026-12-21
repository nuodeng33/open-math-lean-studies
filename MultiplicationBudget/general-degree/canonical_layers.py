"""Positive polynomial spaces, their linear closure and layer contractions.

Uses python-flint. The certificate consists of ranks and univariate gcds.
"""

from itertools import combinations, permutations
from itertools import combinations_with_replacement as cwr

from flint import nmod_mat, nmod_poly

p = 101
X = nmod_poly([0, 1], p)
base = [(1, 1), (2, 2), (4, 4), (8, 4)]
charts = {str(i): base[:i] for i in range(1, 5)}
charts.update(
    {
        "5": base + [(12, 8)],
        "6A": base + [(12, 4), (16, 16)],
        "6B": base + [(12, 8), (20, 12)],
        "6C": base + [(12, 12), (24, 8)],
        "7": base + [(12, 12)] * 2 + [(24, 20)],
        "8": base + [(12, 2), (14, 14), (14, 14), (28, 28)],
        "9": base[:3] + [(8, 1), (9, 9), (9, 9), (18, 18), (18, 18), (36, 36)],
        "10": base[:2]
        + [(4, 2), (6, 2), (8, 6), (14, 8), (14, 8), (22, 22), (22, 22), (44, 44)],
    }
)
charts["11I"] = charts["9"][:8] + [(36, 36)] * 2 + [(72, 36)]
charts["11II"] = (
    base[:2]
    + [(4, 2), (6, 6), (12, 6), (12, 6)]
    + [(18, 18)] * 2
    + [(36, 36)] * 2
    + [(72, 36)]
)
charts["9II"] = charts["11II"][:8] + [(36, 36)]
charts["12"] = base + [(12, 4)] + [(16, 16)] * 3 + [(32, 32)] * 3 + [(64, 64)]
new_relations = {
    "12": {9: 1},
    "8": {6: 1},
    "9": {5: 1},
    "10": {4: 1, 5: 1, 8: 2},
    "11I": {5: 1},
    "11II": {4: 1, 7: 1},
    "9II": {4: 1, 7: 1},
}


def sample(ops, seed=1):
    # Positions are in creation order. The second and any further
    # subtraction from the same head use that original head every time.
    V = [X]
    levels = [0]
    labels = [1]
    for a, b in ops:

        def ff(v):
            nonlocal seed
            u = V[labels.index(v)]
            for j, d in enumerate(labels):
                if d < v:
                    seed = seed * 48271 % 2147483647
                    u += V[j] * (seed % p)
            return u

        y = ff(a) * ff(b)
        label = a + b
        if label in labels:
            y -= V[labels.index(label)]
            label = max(
                a + max((z for z in labels if z < b), default=0),
                b + max((z for z in labels if z < a), default=0),
            )
        assert y.degree() == label
        level = 1 + max(h for j, h in zip(labels, levels) if j <= max(a, b))
        levels.append(level)
        V.append(y)
        labels.append(label)
    # Use echelon degrees for the table, while keeping the actual
    # difference vectors for the block omission check.
    pivots = {}
    for y in V:
        v = y
        while v and v.degree() in pivots:
            d = v.degree()
            v = v - pivots[d] * v[d]
        assert v
        pivots[v.degree()] = v * pow(int(v[v.degree()]), -1, p)
    return V, levels, list(pivots)


def omission_test(V, n, h, k_old):
    # Switch from difference vectors back to original monic products.
    raw = [V[n - h]] + [v + V[n - h] for v in V[n - h + 1 : n]]
    for j in range(h):
        part = V[: n - h] + raw[:j] + raw[j + 1 :]
        A = [v * w for v, w in cwr(part, 2)]
        # The relation space is just the one on the completed old space.
        assert len(A) + len(V) - mat(A + V).rank() == n - 1 + k_old
    return h


def mat(V):
    return nmod_mat([[int(v[j]) for j in range(max(map(len, V)))] for v in V], p)


def rowspace(A):
    r, k = A.rref()
    return nmod_mat(
        [r.entries()[i * A.ncols() : (i + 1) * A.ncols()] for i in range(k)], p
    )


def inspect(name, C, seed=1):
    V, lv, deg = sample(C, seed)
    assert len(V) == mat(V).rank()
    assert lv == sorted(lv)
    out = []
    kernel = 0
    for s in range(max(lv) + 1):
        n = sum(j <= s for j in lv)
        h = sum(j == s for j in lv)
        Q = list(cwr(range(n), 2))
        A = [V[i] * V[j] for i, j in Q]
        kernel += new_relations.get(name, {}).get(n, 0)
        S = mat(A)
        k = len(Q) - S.rank()
        assert k == kernel, (name, n, k, kernel)
        T = mat(A + V)
        d = S.rank() + len(V) - T.rank() - (n - 1)
        assert d == lv.count(s + 1), (n, k, d, lv.count(s + 1))
        detail = "-"
        if (h == 3 or (h == 2 and name.startswith("11") and d == 1)) and d:
            old = kernel - new_relations.get(name, {}).get(n, 0)
            detail = "omit" + str(omission_test(V, n, h, old))
        elif h == 2 and d:
            M, kk = T.transpose().nullspace()
            # columns represent relations, rows of Z are h=2 contractions of lifts with T covectors
            basis = []
            for r in range(kk):
                a = [[0] * n for _ in range(2)]
                for t, (i, j) in enumerate(Q):
                    if j >= n - 2:
                        a[j - n + 2][i] += int(M[t, r])
                    if i >= n - 2:
                        a[i - n + 2][j] += int(M[t, r])
                basis.append(a[0] + a[1])
            D = rowspace(nmod_mat(basis, p))
            B = [
                [nmod_poly([int(D[i, j]), int(D[i, j + n])], p) for j in range(n)]
                for i in range(D.nrows())
            ]

            def det(rows, matrix=B):
                ans = X * 0
                for perm in permutations(rows):
                    v = X**0
                    for j, r in enumerate(perm):
                        v *= matrix[j][r]
                        if sum(t > r for t in perm[:j]) % 2:
                            v = -v
                    ans += v
                return ans

            minors = [det(rows) for rows in combinations(range(n), len(B))]
            v = minors[0]
            for z in minors:
                v = v.gcd(z)
            assert len(B) == d + new_relations.get(name, {}).get(n, 0)
            top = max(z.degree() for z in minors)
            assert top == len(B)
            assert v.degree() == 0
            detail = f"{len(B)}/{top}/{v.degree()}"
        out.append((n, k, d, detail))
    print(
        name,
        ",".join(map(str, deg[1:])),
        "ker",
        "".join(str(k) for _, k, _, _ in out),
        "tests",
        *(detail for *_, detail in out if detail != "-"),
    )
    return out


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for key, C in charts.items():
        inspect(key, C)
