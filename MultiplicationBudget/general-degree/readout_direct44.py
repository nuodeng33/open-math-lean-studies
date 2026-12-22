"""Independent rational check on uncompressed relation spaces."""

from functools import lru_cache
from itertools import combinations_with_replacement

from flint import fmpq_mat as Mat
from flint import fmpq_mpoly_ctx as Ring
from flint import nmod_mat

A = Ring.get(["a", "b", "d", "e", "f", "x", "y", "t", "u"])
a, b, d, e, f, x, y, t, u = A.gens()
one, zero = A.constant(1), A.constant(0)
wt = [2, 3, 0, 0]
pairs = list(combinations_with_replacement(range(4), 2))
powers = [wt[i] + wt[j] for i, j in pairs]


def con(p, q, i):
    return sum((r * q[i - j] for j, r in enumerate(p) if 0 <= i - j < len(q)), zero)


def build():
    q = [one, a, b, d, e, f]
    p = [one]
    for n in range(1, 7):
        p.append(-con(q, p, n))
    base = [con(p, q, i) for i in range(12)]
    theta = t + 2 * u
    s = [2 * u, 2 * u * a, 2 * u * b + x, 2 * u * d + y, theta * e]
    r = [2 * u, 2 * u * p[1], zero, zero, zero, theta * p[5]]

    def first(i):
        return con(q, r, i) + con(p, s, i) - (base[i] * u if i in (8, 9) else zero)

    for j in range(2, 5):
        r[j] = -first(j)
    assert first(0) == 4 * u and not first(1) and first(10) == base[10] * theta
    mixed = 2 * theta * (u - theta)
    leading = 2 * (mixed + u * u)
    P = [leading, leading * p[1], zero, 2 * u * r[3] + (mixed - 2 * u * u) * p[3], zero]
    S = [leading, leading * q[1], 2 * u * s[2] + (mixed - 2 * u * u) * q[2], zero]

    def second(i):
        return (
            con(q, P, i)
            + con(p, S, i)
            + 2 * con(r, s, i)
            - (base[i] * mixed if i in (8, 9) else zero)
        )

    for vec, idx in [(P, 2), (S, 3), (P, 4)]:
        vec[idx] = -second(idx)
    assert second(0) == 4 * mixed + 12 * u * u and not second(1)
    xx = [x, y, t, u]
    return (
        [base[7] * xx[i] * xx[j] for i, j in pairs]
        + [first(k) * v for k in range(5, 10) for v in xx]
        + [second(k) for k in range(5, 10)]
    )


def mon_weight(m):
    return sum((i + 1) * int(e) for i, e in enumerate(m))


@lru_cache(None)
def monos(n, j=5):
    if not j:
        return [()] if not n else []
    return [p + (i,) for i in range(n // j + 1) for p in monos(n - i * j, j - 1)]


def matrix(weight, rel, no_a=False):
    keys = [
        (j, m)
        for j, q in enumerate(powers)
        for m in monos(weight - q)
        if not no_a or m[0] == 0
    ]
    index = {k: i for i, k in enumerate(keys)}
    rows = []
    for poly in rel:
        terms = []
        for mm, val in poly.terms():
            if no_a and mm[0]:
                continue
            side = tuple(i for i, d in enumerate(mm[5:]) for _ in range(int(d)))
            terms.append((pairs.index(side), tuple(map(int, mm[:5])), val))
        if not terms:
            continue
        degree = {mon_weight(m) + powers[j] for j, m, val in terms}
        assert len(degree) == 1
        for extra in monos(weight - degree.pop()):
            if no_a and extra[0]:
                continue
            rows.append(
                {
                    index[j, tuple(x + y for x, y in zip(m, extra, strict=True))]: val
                    for j, m, val in terms
                }
            )
    return keys, rows


def exact(keys, rows, idx, power):
    n = len(keys)
    # A modular rank lower bound for the full matrix, then a separate
    # rational kernel on just the columns outside the chosen monomial ideal.
    prime = 65521
    assert all(prime % k for k in range(2, 257))
    A = nmod_mat(len(rows), n, prime)
    order = {
        j: i for i, j in enumerate(j for j, (_, m) in enumerate(keys) if m[idx] < power)
    }
    B = Mat(len(rows), len(order))
    for i, row in enumerate(rows):
        for j, r in row.items():
            A[i, j] = int(r.p) * pow(int(r.q), -1, prime) % prime
            if j in order:
                B[i, order[j]] = r
    rank = A.rank()
    print("Rank", rank, "rows", len(rows), "columns", n, "mod", prime, flush=True)
    print("Rational tail", B.nrows(), B.ncols(), flush=True)
    rank2 = B.rank()
    print("Nullity upper and lower bounds", n - rank, B.ncols() - rank2, flush=True)
    assert n - rank == B.ncols() - rank2
    return n - rank


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    rel = build()
    assert len(rel) == 35
    keys, rows = matrix(25, rel)
    assert exact(keys, rows, 0, 3) == 10
    print("All monomials divisible by a^3 vanish at weight 25")
    keys, rows = matrix(32, rel, True)
    assert exact(keys, rows, 1, 2) == 6
    print("After setting a=0, all monomials divisible by b^2 vanish at weight 32")
    # These rows after a=b=0 suffice for the remaining elementary pivots.
    assert rel[0].subs({0: 0, 1: 0}) == -2 * d * e * x * x
    piv = [row.subs({0: 0, 1: 0}) // x for row in rel[10:30:4]]
    assert piv[0] == -2 * d * x - f * (t + 2 * u)
    assert piv[1].subs({2: 0}) == -2 * e * x
    assert piv[2].subs({2: 0}) == -2 * e * y - 2 * f * x
    assert piv[3].subs({2: 0}) == -2 * e * e * t - 3 * e * e * u - 2 * f * y
    assert piv[2].subs({3: 0}) == -2 * f * x
    print("Final pivots checked in the two remaining cases")
    print("PASS")
