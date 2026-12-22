"""Direct finite-field cross-check of the weight-25 presentation in LOW-READOUT-44.

No calls to readout44.py, its closed-form kernel or its compressed spaces.
"""

from functools import cache
from itertools import combinations_with_replacement

from flint import nmod_mat, nmod_mpoly_ctx

modulus = 65521
ctx = nmod_mpoly_ctx.get(("a", "b", "d", "e", "f"), modulus)
zero = ctx.constant(0)
one = ctx.constant(1)
pairs = list(combinations_with_replacement(range(4), 2))
weight = [2, 3, 0, 0]
degrees = [weight[i] + weight[j] for i, j in pairs]


def convolution(x, y, i):
    return sum((v * y[i - j] for j, v in enumerate(x) if 0 <= i - j < len(y)), zero)


def rebuild():
    q = [one, *ctx.gens()]
    p = [one]
    for i in range(1, 7):
        p.append(-convolution(p, q, i))
    cof = [convolution(p, q, i) for i in range(12)]
    relations = [[cof[7] if j == i else zero for j in range(10)] for i in range(10)]
    columns = []
    tests = []
    for i in range(4):
        x, y, t, u = [one if j == i else zero for j in range(4)]
        alpha = t + 2 * u
        r = [2 * u, 2 * u * p[1], zero, zero, zero, alpha * p[5]]
        s = [2 * u, 2 * u * q[1], 2 * u * q[2] + x, 2 * u * q[3] + y, alpha * q[4]]

        def res(j, r=r, s=s, u=u):
            corr = cof[j] * u if j in (8, 9) else zero
            return convolution(q, r, j) + convolution(p, s, j) - corr

        for j in (2, 3, 4):
            r[j] = -res(j)
        tests.append([res(j) for j in range(5, 10)])
        columns.append((alpha, u, r, s))
    for eq in range(5):
        for j in range(4):
            row = [zero] * 10
            for i in range(4):
                row[pairs.index(tuple(sorted([i, j])))] = tests[i][eq]
            relations.append(row)

    mixed = []
    for i, j in pairs:
        alpha, u, r, s = columns[i]
        beta, v, R, S = columns[j]
        h = u * beta + v * alpha - 2 * alpha * beta
        lead = 2 * (h + u * v)
        I = [
            lead,
            lead * p[1],
            zero,
            u * R[3] + v * r[3] + (h - 2 * u * v) * p[3],
            zero,
        ]
        J = [lead, lead * q[1], u * S[2] + v * s[2] + (h - 2 * u * v) * q[2], zero]

        def residual(j, I=I, J=J, R=R, S=S, r=r, s=s, h=h):
            return (
                convolution(I, q, j)
                + convolution(p, J, j)
                + convolution(R, s, j)
                + convolution(r, S, j)
                - (h * cof[j] if j in (8, 9) else zero)
            )

        I[2] = -residual(2)
        J[3] = -residual(3)
        I[4] = -residual(4)
        mixed.append([residual(k) * (1 if i == j else 2) for k in range(5, 10)])
    relations.extend(map(list, zip(*mixed)))
    return relations


@cache
def monomials(n, k=5):
    if k == 0:
        return [()] if n == 0 else []
    return [(*m, i) for i in range(n // k + 1) for m in monomials(n - k * i, k - 1)]


def check(target=25):
    basis = [(i, m) for i in range(10) for m in monomials(target - degrees[i])]
    idx = {k: j for j, k in enumerate(basis)}
    inputs = []
    for row in rebuild():
        support = [
            (i, m, int(v)) for i, V in enumerate(row) for m, v in V.to_dict().items()
        ]
        degs = {
            degrees[i] + sum((j + 1) * x for j, x in enumerate(m))
            for i, m, v in support
        }
        assert len(degs) == 1
        inputs.extend((support, mu) for mu in monomials(target - degs.pop()))
    A = nmod_mat(len(inputs), len(basis), modulus)
    for i, (support, mu) in enumerate(inputs):
        for j, mon, v in support:
            A[i, idx[j, tuple(x + y for x, y in zip(mon, mu, strict=True))]] = v
    U, rank = A.rref()
    print("Direct matrix modulo", modulus, A.nrows(), A.ncols(), "rank", rank)
    assert rank == 2790
    # Every weight-25 monomial divisible by a^3 must lie in the row span.
    pivots = {}
    j = 0
    for i in range(rank):
        while not U[i, j]:
            j += 1
        pivots[j] = i
        j += 1
    free = [j for j in range(A.ncols()) if j not in pivots]
    count = 0
    for j, (idx, mon) in enumerate(basis):
        if mon[0] >= 3:
            assert j in pivots and all(not U[pivots[j], k] for k in free)
            count += 1
    print("Verified every weight-22 monomial after multiplication by a^3, total", count)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check()
