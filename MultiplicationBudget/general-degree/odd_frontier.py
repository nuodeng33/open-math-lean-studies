"""Two neighboring odd-degree tests in MF-25. Standard Python 3.9+.
Run with assertions enabled. No data files, external packages or floating point.
"""

from collections import Counter
from functools import lru_cache

if not __debug__:
    raise RuntimeError("enable assertions")

# Lower witness. Coefficients are polynomials modulo 101 and first derivatives.
# A jet is a dictionary. Its value occupies key -1. Each remaining key
# represents one independently varied weight.
prime = 101


# Sparse polynomial differential in fixed controls, values have key -1.
def addpoly(a, b):
    c = dict(a)
    for j, y in b.items():
        c[j] = (c.get(j, 0) + y) % prime
    return {j: y for j, y in c.items() if y}


def mulpoly(a, b):
    c = {}
    for i, x in a.items():
        for j, y in b.items():
            c[i + j] = (c.get(i + j, 0) + x * y) % prime
    return {j: y for j, y in c.items() if y}


def mon(n, c=1):
    return {-1: {n: c % prime}} if c % prime else {}


def value(i):
    return i.get(-1, {})


def add(*terms):
    c = {}
    for a in terms:
        for j, t in a.items():
            c[j] = addpoly(c.get(j, {}), t)
    return c


def mult(a, b):
    return add(
        {j: mulpoly(t, value(b)) for j, t in a.items()},
        {j: mulpoly(t, value(a)) for j, t in b.items() if j != -1},
    )


def neg(a):
    return mult(mon(0, -1), a)


def new(basis):
    global cursor
    ans = {}
    for u in basis:
        ans[cursor] = value(u)
        cursor += 1
    return ans


def rank(Y, d):
    R = {}
    for j, c in Y.items():
        assert all(i <= d for i in c)
        if j == -1:
            continue
        v = dict(c)
        while v:
            t = max(v)
            if t not in R:
                inv = pow(v[t], -1, prime)
                R[t] = {u: w * inv % prime for u, w in v.items()}
                break
            w = v[t]
            v = addpoly(v, {u: -w * y for u, y in R[t].items()})
    return len(R)


def lower(seed):
    global cursor
    cursor = 0

    def coef():
        nonlocal seed
        seed = (97 * seed + 23) % 1009
        return (seed % 7) - 3

    def L(B):
        return add(new(B), *(mult(mon(0, coef()), w) for w in B))

    X = mon(1)
    X2 = mon(2)
    t = L([mon(0)])
    Q = add(mon(4), mult(t, mon(3)))
    R = add(mon(8), mult(mon(7, 2), t), L([mon(6), mon(5), mon(3)]))
    H = mult(add(R, L([X, X2, Q])), X)
    A = [X, X2, Q, R]
    B = mult(add(H, L(A)), add(H, L(A)))
    C = add(mult(add(H, L(A)), add(H, L(A))), neg(B))
    A += [H, C]
    D = mult(add(B, L(A)), add(B, L(A)))
    E = add(mult(add(B, L(A)), add(B, L(A))), neg(D))
    A += [B]
    G = mult(add(D, L(A + [E])), add(E, L(A)))
    out = L([mon(0)] + A + [D, E, G])
    return cursor, rank(out, 71), value(out).get(71, 0), max(value(C)), max(value(E))


# Upper obstruction. Each triple (a,b,z) in a history records two input
# degrees and the newly created pivot. The tuple D is in decreasing order.
@lru_cache(maxsize=60000)
def gate(D, a, b, z):
    k = len(D) - 2

    def forced(x, y):
        return {x + v for v in D if 0 < v < y and x + v > z and x + v not in D}

    L, R = forced(a, b), forced(b, a)
    cost = D.index(a) + D.index(b)
    by_vector = 2 * k - z + sum(v < z for v in D)
    base = max(cost + max(len(L), len(R)), by_vector, int(k == 2 and z == 8))
    together = max(base, cost + len(L | R))
    quadratic = together
    if len(D) >= 4 and D[:2] == (2 * a, a) and a == b:
        h = D[2]
        if 2 * h > max(z, a + D[3]):
            quadratic = max(quadratic, cost + 2)
    return base, together, quadratic


def stronger(hist, r):
    D = (1, 0)
    fees = [0, 0, 0]
    m = len(hist)
    for a, b, z in hist:
        fees = [x + y for x, y in zip(fees, gate(D, a, b, z))]
        D = tuple(sorted((*D, z), reverse=True))
    budget = m * m + 1 - r - sum(d > r for d in D)
    assert fees[0] <= budget
    if fees[1] > budget:
        return "union"
    if fees[2] > budget:
        return "quadratic"

    D = (1, 0)
    loss = 0
    for i, (a, b, z) in enumerate(hist):
        j = m - i
        # The end block is entirely above the old maximum, yet uses
        # factors of old degrees only. Hence every input lies in V_i.
        if j >= 2 and all(f <= D[0] < new for f, g, new in hist[i:]):
            n = len(D) - 1
            q = min(2 * j, n)
            dim = q * n - q * (q - 1) // 2
            if D[0] <= r < 2 * D[0]:
                ell = 1 + sum(D[0] + v > max(2 * D[1], r) for v in D[1:-1])
                dim -= min(q, ell)
            if i * (i - 1) - loss + len(D) + dim < r + 1:
                return "parallel"
        loss += gate(D, a, b, z)[0]
        D = tuple(sorted((*D, z), reverse=True))
    raise AssertionError(("unresolved path", hist, fees))


def upper(m, r, report=True):
    # A shorter independent-output program is excluded by the elementary
    # normalized count using (m-1) gates.
    assert (m - 1) ** 2 + 2 < r + 1
    budget = m * m + 1 - r
    counts = Counter()
    exclusions = Counter()

    def walk(D, loss, hist):
        k = len(hist)
        h = sum(u > r for u in D)
        if loss + h > budget or D[0] * 2 ** (m - k) < r:
            return
        counts[k] += 1
        if r in D:
            counts["target present"] += 1
        last = k == m - 1
        for i, a in enumerate(D[:-1]):
            for j in range(i, len(D) - 1):
                b = D[j]
                if loss + h + i + j > budget:
                    break
                y = a + b
                if last and D[0] > r and hist[-1][2] == D[0] and y < D[0]:
                    # This product cannot use the last maximum, which
                    # cannot occur in the final readout either.
                    continue
                repeated = (a, b, y) in hist
                if y not in D:
                    choices = (y,)
                else:
                    cap = y - 1
                    if repeated:
                        cap = min(cap, max(a + D[j + 1], b + D[i + 1]))
                    if last and r not in D:
                        choices = (r,) if r <= cap else ()
                    else:
                        choices = (v for v in range(3, cap + 1) if v not in D)
                for z in choices:
                    if last:
                        if z > r:
                            continue
                        if r not in D and z != r:
                            continue
                    if (
                        repeated
                        and a == b == D[1]
                        and z > max(a, 2 * D[2])
                        and z - a not in D
                    ):
                        continue
                    charge = gate(D, a, b, z)[0]
                    if loss + charge + h > budget:
                        continue
                    nxt = hist + ((a, b, z),)
                    if last:
                        assert z <= r and (z == r or r in D)
                        exclusions[stronger(nxt, r)] += 1
                    else:
                        walk(tuple(sorted((*D, z), reverse=True)), loss + charge, nxt)

    walk((1, 0), 0, ())
    if report:
        print("prefixes:", [counts[i] for i in range(m)])
        print("prefixes already containing target:", counts["target present"])
        print("complete paths before enhanced tests:", sum(exclusions.values()))
        print("exclusions:", dict(sorted(exclusions.items())))
    return counts, exclusions


if __name__ == "__main__":
    witness = lower(7)
    assert witness == (73, 72, 59, 17, 35)
    print(
        "m=9, degree=71, parameters, rank, leading residue, intermediate degrees:",
        witness,
    )
    counts, excluded = upper(10, 89)
    assert [counts[i] for i in range(10)] == [
        1,
        1,
        2,
        9,
        71,
        322,
        2093,
        11849,
        46535,
        108778,
    ]
    assert counts["target present"] == 348
    assert excluded == {"parallel": 49, "quadratic": 25, "union": 1}
    print("m=10, degree=89: no remaining history")
    for degree in range(90, 102):
        c, e = upper(10, degree, report=False)
        assert e == ({"parallel": 32, "quadratic": 5} if degree == 90 else {})
        print(
            "m=10, degree",
            degree,
            "last prefix count",
            c[9],
            "excluded",
            dict(sorted(e.items())),
        )
    print("PASS: no surviving history in 89 through 101")
