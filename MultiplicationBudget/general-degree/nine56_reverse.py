"""Nine nonmaximal cancellations at degree 56 via independent scalar reverse AD.

All gate values and their first variations are checked by interpolation
through their formal degree before cancellations (at most 96).
"""

P = 1009

PREFIX = ((1, 1, 2), (2, 2, 4), (4, 4, 8))
COMMON = ((8, 4, 12),)
LOW = ((12, 12, 24), (12, 12, 16))
PATHS = {
    17: COMMON + LOW + ((16, 16, 32), (32, 24, 56)),
    18: COMMON + ((12, 4, 16), (16, 16, 32), (16, 16, 24), (32, 24, 56)),
    22: ((8, 8, 16), (16, 8, 24), (24, 24, 48), (24, 24, 28), (28, 28, 56)),
    23: COMMON + LOW + ((24, 16, 40), (40, 16, 56)),
    24: COMMON + LOW + ((16, 12, 28), (28, 28, 56)),
    36: COMMON + ((12, 12, 24), (24, 24, 48), (24, 24, 32), (32, 24, 56)),
    37: COMMON + ((12, 12, 24), (24, 24, 48), (24, 24, 28), (28, 28, 56)),
    45: COMMON + ((12, 12, 24), (12, 12, 14), (14, 14, 28), (28, 28, 56)),
    46: COMMON + ((12, 8, 20), (20, 20, 40), (20, 20, 28), (28, 28, 56)),
}


def rank_and_minor(rows):
    rows = [r.copy() for r in rows]
    accepted = []
    det = 1
    for j in range(len(rows[0])):
        m = len(accepted)
        r = next((k for k in range(m, len(rows)) if rows[k][j]), None)
        if r is None:
            continue
        if m != r:
            rows[m], rows[r] = rows[r], rows[m]
            det = -det
        det = det * rows[m][j] % P
        accepted.append(j)
        inv = pow(rows[m][j], -1, P)
        for k in range(m + 1, len(rows)):
            factor = rows[k][j] * inv % P
            rows[k] = [(a - factor * b) % P for a, b in zip(rows[k], rows[m])]
    return len(accepted), det, accepted


def evaluate(index, x):
    val, tape, pars = [], [], []
    seed = 19

    def node(value, *parents):
        val.append(value % P)
        tape.append(parents)
        return len(val) - 1

    def draw():
        nonlocal seed
        seed = seed * 48271 % 2147483647
        pars.append(node(seed))
        return pars[-1]

    def add(i, j):
        return node(val[i] + val[j], (i, 1), (j, 1))

    def sub(i, j):
        return node(val[i] - val[j], (i, 1), (j, -1))

    def mul(i, j):
        return node(val[i] * val[j], (i, val[j]), (j, val[i]))

    V = {1: node(x)}
    first = {}
    formal = {1: 1}
    for a, b, w in PREFIX + PATHS[index]:
        head = a + b
        L = {j: draw() for j in sorted(V) if j < a}
        R = {j: draw() for j in sorted(V) if j < b}
        if head in V:
            assert a == b
            LL, RR = first[head]
            for j in sorted(L, reverse=True):
                if a + j <= w:
                    break
                target = add(LL[j], RR[j])
                if (index, j) in ((22, 8), (45, 4)):
                    j2 = 2 * j
                    # At this row the product of the higher pair of
                    # lower heads contributes to the coefficient as well.
                    target = sub(add(target, mul(LL[j2], RR[j2])), mul(L[j2], R[j2]))
                R[j] = sub(target, L[j])
        else:
            first[head] = L, R

        def line(h, lower):
            value = V[h]
            for j in lower:
                value = add(value, mul(lower[j], V[j]))
            return value

        raw = mul(line(a, L), line(b, R))
        V[w] = sub(raw, V[head]) if head in V else raw
        formal[w] = max(formal[j] for j in V if j <= a and j != w) + max(
            formal[j] for j in V if j <= b and j != w
        )
        if head != w:
            formal[w] = max(formal[w], formal[head])
    out = draw()
    for register in V.values():
        out = add(out, mul(draw(), register))
    adj = [0] * len(val)
    adj[out] = 1
    for i in range(out, -1, -1):
        for j, weight in tape[i]:
            adj[j] = (adj[j] + adj[i] * weight) % P
    assert max(formal.values()) <= 96
    return [val[V[j]] for j in V] + [val[out]] + [adj[i] for i in pars]


def test(index):
    table = [evaluate(index, x) for x in range(97)]
    J = [r[10:] for r in table[:57]]
    rank, minor, accepted = rank_and_minor(J)
    assert rank == 57
    # The highest nonzero forward difference gives the exact polynomial
    # degree since all formal degrees are less than the prime.
    degrees = [0] * len(table[0])
    for k in range(97):
        for i, a in enumerate(table[0]):
            if a:
                degrees[i] = k
        table = [[(a - b) % P for a, b in zip(x, y)] for x, y in zip(table[1:], table)]
    labels = [1] + [w for _, _, w in PREFIX + PATHS[index]]
    assert degrees[:9] == labels
    assert degrees[9] == 56 and max(degrees[10:]) <= 56
    print(
        index,
        "pivots",
        labels,
        "rank",
        rank,
        "minor",
        minor,
        "unused",
        [i for i in range(len(J[0])) if i not in accepted],
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for index in PATHS:
        test(index)
    print("PASS")
