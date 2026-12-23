"""Weighted rank and exceptional mark checks for NIL-AVOID-44."""

from functools import lru_cache
from itertools import combinations

from flint import fmpq as Q
from flint import fmpq_poly, nmod_mat, nmod_mpoly_ctx

import nil_five44 as ref

p = 65521
names = ("a", "b", "c", "d", "e")
R = nmod_mpoly_ctx.get(names, p)
vs = R.gens()
a, b, c, d, e = vs
G = [e, d, c, b, a, 1]
T = [0] * 11 + [1]
for i in reversed(range(7)):
    f = T[i + 5]
    for j in range(6):
        T[i + j] -= f * G[j]
m, l, s, r, c4 = T[:5]
U = [c4, r, 2 * s + a * r, 8 * l + 4 * b * r - 3 * a * a * r - 6 * a * (2 * s + a * r)]
M = [[v.derivative(i) for i in range(5)] for v in U]


def det(A):
    if not A:
        return 1
    return sum(
        (-1) ** i * x * det([r[:i] + r[i + 1 :] for r in A[1:]])
        for i, x in enumerate(A[0])
    )


def submat(A, I, J):
    return [[A[i][j] for j in J] for i in I]


def minors(k):
    return [
        det(submat(M, I, J))
        for I in combinations(range(4), k)
        for J in combinations(range(5), k)
    ]


Max = minors(4)


def testquad(I=(0, 1, 2), J=(0, 1, 2, 3)):
    v = [0] * 5
    for i, k in enumerate(J):
        v[k] = (-1) ** i * det(submat(M, I, J[:i] + J[i + 1 :]))
    d2 = [sum(g[j].derivative(k) * v[j] * v[k] for j in J for k in J) for g in M]
    return [
        det([row + [q] for row, q in zip(submat(M, range(4), K), d2, strict=True)])
        for K in combinations(range(5), 3)
    ]


def deg(f):
    q = f.monoms()
    if not q:
        return -1
    return sum(int(i) * j for i, j in enumerate(q[0], 1))


@lru_cache(None)
def span(deg, K):
    if deg < 0:
        return []
    if not K:
        return [()] if deg == 0 else []
    return [
        (j, *v) for j in range(deg // K[0] + 1) for v in span(deg - K[0] * j, K[1:])
    ]


def macaulay(generators, degree, idx=(0, 1, 2, 3, 4)):
    weights = tuple(i + 1 for i in idx)
    columns = {a: k for k, a in enumerate(span(degree, weights))}
    proj = {n: 0 for i, n in enumerate(names) if i not in idx}
    rows = []
    for g in generators:
        f = g.subs(proj) if proj else g
        if f.is_zero():
            continue
        d = deg(f)
        assert all(sum(i * j for i, j in enumerate(m, 1)) == d for m in f.monoms())
        coeff = [(tuple(int(q[i]) for i in idx), int(c)) for q, c in f.terms()]
        for v in span(degree - d, weights):
            row = [0] * len(columns)
            for e, x in coeff:
                row[columns[tuple(a + b for a, b in zip(v, e, strict=True))]] = x
            rows.append(row)
    matrix = nmod_mat(rows, p)
    rank = matrix.rank()
    print(
        "weights",
        weights,
        "degree",
        degree,
        "rows",
        len(rows),
        "columns",
        len(columns),
        "rank",
        rank,
    )
    assert rank == len(columns)
    return rank


def repeated():
    F, G, F1, G1, F2, G2 = ref.F, ref.G, ref.F1, ref.G1, ref.F2, ref.G2
    h, m, j, a, b, u = ref.h, ref.m, ref.j, ref.a, ref.b, ref.t
    P = u * u / 4
    B = 2 * a * a - b + a * u - P
    J = u * B / 2
    phi3 = F[3] + (a + u) * G[3] - J
    c0 = F1[3] + (a + u) * G1[3] - h * B - j * u - 2 * P
    c1 = F1[2] + (a + u) * G1[2] - j * B - J - h * phi3
    d0 = F2[3] + (a + u) * G2[3] - u * m - h * (2 * j + u)
    d1 = F2[2] + (a + u) * G2[2] - B * m - h * c0 - j * j - j * u - P
    e0, e1 = u * c0 - 2 * c1, u * d0 - 2 * d1
    assert e0.degree() == 3 and e1.degree() == 2
    assert e0.gcd(e1) == 1
    print("repeated-arm degrees", e0.degree(), e1.degree(), "gcd", e0.gcd(e1))


def exceptional():
    # Homogeneous one-parameter comparisons at parameter one.
    X = fmpq_poly([0, 1])
    W = X**2 - Q(3, 4) * X + Q(21, 32)
    V = (X + 1) * W - Q(77, 96)
    coeff = V**3 * W
    assert all(coeff[i] == 0 for i in (10, 9, 8)) and coeff[7] == Q(77, 512)
    G = X**5 + X**4 + Q(3, 2) * X**3 + Q(5, 2) * X**2 + Q(35, 8) * X + Q(63, 8)
    coeff = G * ((X - 2) * G + Q(231, 8))
    assert all(coeff[i] == 0 for i in range(5, 11)) and coeff[4] == Q(33, 8)
    print("exceptional high coefficients", Q(77, 512), Q(33, 8))


def check():
    if not __debug__:
        raise RuntimeError("enable assertions")
    assert all(p % i for i in range(2, 257))
    print("prime", p)
    minor3 = minors(3)
    assert macaulay([c4] + minor3, 30) == 674
    dpoint = dict.fromkeys(names, 0)
    dpoint["d"] = 1
    assert any(q.subs(dpoint) for q in minor3)
    print("d-axis excluded")
    assert macaulay([c4] + Max + [c**2 + b**3], 60, (1, 2, 3, 4)) == 419
    aug = testquad((0, 1, 2), (1, 2, 3, 4))
    assert macaulay([c4] + Max + aug, 60, (1, 2, 3, 4)) == 419
    repeated()
    exceptional()
    print("PASS")


if __name__ == "__main__":
    check()
