"""Exact weighted module and last two eliminations in LOW-READOUT-44.

The coefficient ring is QQ[a,b,d,e,f], with respective weights 1 through 5.
Rows below encode polynomial relations on ten symmetric products, so there
is no rank-three assumption on the angular first-order system.
"""

import collections
import functools
import itertools

from flint import fmpq_mat, fmpq_mpoly_ctx

ctx = fmpq_mpoly_ctx.get(("a", "b", "d", "e", "f"))
a, b, d, e, f = ctx.gens()
C = ctx.constant
Z = C(0)


def recip(q, n):
    p = [C(1)]
    for i in range(1, n + 1):
        p.append(-sum(q[j] * p[i - j] for j in range(1, min(i + 1, len(q)))))
    return p


def conv(x, y, i):
    return sum((w * y[i - j] for j, w in enumerate(x) if 0 <= i - j < len(y)), Z)


def angular():
    q = [C(1), a, b, d, e, f]
    h = recip(q, 7)
    p = h[:7]
    eq = [h[7]]
    la, mu, ga, zz = [-conv(q, p, i) for i in [8, 9, 10, 11]]
    psi = [conv(p, p, j) for j in range(9)]
    M = [
        [
            psi[j],
            psi[j - 1],
            q[4] * psi[j - 2] + (p[5] if j == 3 else 0),
            -2 * q[5] * psi[j - 3]
            - (
                2 * p[6]
                if j == 4
                else 3 * la
                if j == 6
                else 3 * (mu + p[1] * la)
                if j == 7
                else 0
            ),
        ]
        for j in range(3, 8)
    ]
    return q, p, eq, M, (la, mu, ga, zz)


def det(mat):
    ans = Z
    for perm in itertools.permutations(range(len(mat))):
        neg = sum(i > j for idx, i in enumerate(perm) for j in perm[idx + 1 :]) % 2
        term = C(1)
        for i, jj in enumerate(perm):
            term *= mat[i][jj]
        ans += -term if neg else term
    return ans


def replace(x, **args):
    return x.compose(*[args.get(str(v), v) for v in ctx.gens()])


def cofactors(M):
    return [(-1) ** i * det([r[:i] + r[i + 1 :] for r in M]) for i in range(4)]


def second(q, p, co, psi):
    powers = [conv(p, p, j) for j in range(6)]
    C1, C2, thw, w = psi
    theta = thw + 2 * w
    h = 2 * theta * (w - theta)
    r = [2 * w * p[i] for i in range(6)]
    v = [2 * w * q[i] for i in range(5)]
    W = [C1, C2, thw * q[4], -2 * q[5] * w]
    for i in range(2, 6):
        r[i] -= conv(W, powers, i - 2)
        if i <= 4:
            v[i] += W[i - 2]
    A = 2 * (h + w * w)
    P2 = [A, A * p[1], Z, 2 * w * r[3] - (2 * w * w - h) * p[3], Z]
    Q2 = [A, A * q[1], 2 * w * v[2] - (2 * w * w - h) * q[2], Z]
    la, mu, _, _ = co

    def residual(i):
        return (
            conv(q, P2, i)
            + conv(p, Q2, i)
            + 2 * conv(r, v, i)
            + (h * la if i == 8 else h * mu if i == 9 else Z)
        )

    P2[2] = -residual(2)
    Q2[3] = -residual(3)
    P2[4] = -residual(4)
    return [residual(i) for i in range(5, 10)]


ids = list(itertools.combinations_with_replacement(range(4), 2))
wt = [2, 3, 0, 0]
weights = [wt[i] + wt[j] for i, j in ids]


def rows():
    q, p, eq, M, co = angular()
    relations = []
    for vec in M:
        for j in range(4):
            row = [Z] * 10
            for i in range(4):
                k = ids.index(tuple(sorted((i, j))))
                row[k] = vec[i]
            relations.append(row)
    cols = {}
    E = lambda i: [C(int(j == i)) for j in range(4)]
    for i, j in ids:
        psi = [v + w for v, w in zip(E(i), E(j))] if i != j else E(i)
        cols[i, j] = second(q, p, co, psi)
    for i in range(5):
        relations.append(
            [
                (
                    cols[x, y][i]
                    if x == y
                    else cols[x, y][i] - cols[x, x][i] - cols[y, y][i]
                )
                for x, y in ids
            ]
        )
    relations += [[eq[0] if i == j else Z for i in range(10)] for j in range(10)]
    return relations


def wtmon(m):
    return sum((i + 1) * x for i, x in enumerate(m))


def linearize(relations):
    dd = collections.defaultdict(list)
    for row in relations:
        terms = [
            (i, m[:5], z) for i, v in enumerate(row) for m, z in v.to_dict().items()
        ]
        values = {weights[i] + wtmon(m) for i, m, w in terms}
        assert len(values) == 1, values
        dd[values.pop()].append(terms)
    return dd


def resolve(relations, top=25):
    R = linearize(relations)
    gen = {}
    mult = {}
    size = collections.defaultdict(int)

    def evalmon(i, m):
        v = gen[i]
        h = weights[i]
        for idx, k in enumerate(m, 1):
            for _ in range(k):
                v = v * mult[idx, h]
                h += idx
        return v

    for z in range(top + 1):
        new = [i for i, w in enumerate(weights) if w == z]
        H = len(new)
        off = {}
        for j in range(1, 6):
            off[j] = H
            H += size[z - j]
        sysrows = []
        for i, j in itertools.combinations(range(1, 6), 2):
            if not size[z - i - j]:
                continue
            A = mult[i, z - i - j]
            B = mult[j, z - i - j]
            for k in range(size[z - i - j]):
                row = [0] * H
                for m in range(size[z - j]):
                    row[off[j] + m] = A[k, m]
                for m in range(size[z - i]):
                    row[off[i] + m] = -B[k, m]
                sysrows += row
        for terms in R[z]:
            row = [0] * H
            for i, m, w in terms:
                if not any(m):
                    row[new.index(i)] += w
                else:
                    j = next(j for j, q in enumerate(m, 1) if q)
                    v = evalmon(i, tuple(q - int(j == k) for k, q in enumerate(m, 1)))
                    for k in range(size[z - j]):
                        row[off[j] + k] += v[0, k] * w
            sysrows += row
        A = fmpq_mat(len(sysrows) // H, H, sysrows)
        L, rank = A.rref()
        size[z] = H - rank
        print(z, A.nrows(), H, rank, size[z], flush=True)
        piv = {next(j for j in range(H) if L[i, j]): i for i in range(rank)}
        free = [j for j in range(H) if j not in piv]

        def extract(i, piv=piv, L=L, free=free):
            if i in piv:
                return [-L[piv[i], j] for j in free]
            return [int(i == j) for j in free]

        def extractrows(st, n, free=free, extract=extract):
            return fmpq_mat(
                n, len(free), [x for i in range(st, st + n) for x in extract(i)]
            )

        for i, k in enumerate(new):
            gen[k] = extractrows(i, 1)
        for j in range(1, 6):
            mult[j, z - j] = extractrows(off[j], size[z - j])
    return mult, size


def gcdall(polylist):
    return functools.reduce(lambda x, y: x.gcd(y), polylist)


def check_b():
    q, p, eq, M, co = angular()

    def rep(v):
        return replace(v, a=Z, b=C(1), f=d * (C(3) / 2 - e))

    assert not rep(eq[0])
    M = [[rep(v) for v in row] for row in M]
    q, p, co = [[rep(v) for v in vals] for vals in [q, p, co]]
    vals = [det(M[:i] + M[i + 1 :]) for i in range(5)]
    for idx in itertools.combinations(range(5), 3):
        psi = cofactors([M[i] for i in idx])
        vals.extend(second(q, p, co, psi))
    assert gcdall([v.subs({2: 0}) for v in vals]).is_constant()

    def strip_d(v):
        while v and not v.subs({2: 0}):
            v = v // d
        return v

    inputs = [strip_d(v) for v in vals if v]
    assert gcdall([inputs[0].resultant(q, 2) for q in inputs[1:]]).is_constant()
    print("No b=1 solution after a=0")


def check_last():
    q, p, eq, M, co = angular()

    def rep(v):
        return replace(v, a=Z, b=Z)

    M = [[rep(v) for v in row] for row in M]
    assert rep(eq[0]) == 2 * d * e
    assert det([[v.subs({2: 0}) for v in row] for row in M[1:]]) == -8 * e**5 * f
    assert [rep(u) for u in q] == [1, 0, 0, d, e, f]
    assert [rep(u) for u in p] == [1, 0, 0, -d, -e, -f, d * d]
    assert [rep(u) for u in co] == [
        e**2 + 2 * d * f,
        -(d**3) + 2 * e * f,
        f**2 - d**2 * e,
        -(d**2) * f,
    ]
    assert [row[2:] for row in M[:1]] == [[-f, -2 * f]]
    print("de=ef=0 at a=b=0")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check_b()
    check_last()
    print("weight rows columns rank quotient")
    M, N = resolve(rows())
    assert [N[i] for i in range(22, 26)] == [12, 11, 14, 10]
    A3 = M[1, 22] * M[1, 23] * M[1, 24]
    assert not A3.rank()
    print("The map a^3 from degree 22 to degree 25 vanishes over QQ")
