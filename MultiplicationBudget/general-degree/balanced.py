"""Find a matched doubling construction for an algebraic upper bound.

Only the target budget and degree are supplied. The search tries an
increasing prefix and balanced parallel duplications of the current head.
Failure has no negative interpretation. Standard Python.
"""

from sys import argv

from bellman import children, rank


def balanced(t, w):
    # w nonterminal gates in t stages, widths differ by at most one
    if w < t or not t:
        return
    q, s = divmod(w, t)
    yield (q + 1,) * s + (q,) * (t - s) + (1,)
    if s:
        yield (q,) * (t - s) + (q + 1,) * s + (1,)


def deficiency(k, widths):
    n = k + 1
    loss = 0
    for b in widths:
        q = n * (n - 1) // 2 + 1
        if b > q:
            return None
        loss += b * (b - 1) + b * max(0, 2 * n - 2 - q + b)
        n += b
    return loss


def seeds(anchor, k, limit, D=(1,), loss=0):
    if len(D) == k + 1:
        if D[0] == anchor:
            yield (), loss
        return
    if D[0] >= anchor or D[0] << (k + 1 - len(D)) < anchor:
        return
    for a, b, z, e in children(D, loss, limit):
        if not D[0] < z <= anchor:
            continue
        for tail, cost in seeds(anchor, k, limit, (z, *D), e):
            yield ((a, b),) + tail, cost


def candidates(m, r):
    overhead = m * m + 1 - r
    for t in reversed(range(2, m + 1)):
        if r % (2**t):
            continue
        anchor = r >> t
        for k in range(m - t + 1):
            if anchor > 2**k:
                continue
            for widths in balanced(t - 1, m - k - 1):
                e = deficiency(k, widths)
                if e is None or e > overhead:
                    continue
                for prefix, loss in seeds(anchor, k, overhead - e):
                    yield prefix, widths, e + loss


def verify(prefix, widths, p=257):
    # indices 0..k. All operands of a block use its frozen old space.
    seed = 1

    def draw():
        nonlocal seed
        seed = seed * 48271 % 2147483647
        return seed % p

    labels = [1]
    steps = []

    def line(index, n):
        return [(index, 1)] + [(j, draw()) for j in range(n) if j != index]

    for a, b in prefix:
        i, j = labels.index(a), labels.index(b)
        steps.append((line(i, i), line(j, j), None))
        labels.append(a + b)
    high = len(prefix)
    for count in widths:
        n = len(labels)
        h = labels[high]
        lower = max([0] + [v for v in labels if v < h])
        for i in range(count):
            steps.append((line(high, n), line(high, n), n if i else None))
            labels.append(h + lower if i else 2 * h)
        high = n
    readout = [draw() for _ in labels]
    r = max(labels)
    if p not in (257, 65537) or p <= r:
        raise ValueError("need a supported prime larger than r")
    rows = []
    for x in range(r + 1):
        V = [x]
        tape = []
        for F, G, minus in steps:
            u, v = (sum(V[i] * c for i, c in f) % p for f in (F, G))
            V.append((u * v - (V[minus] if minus is not None else 0)) % p)
            tape.append((u, v, F, G, minus))
        row = [1] + V
        adj = readout[:]
        for k in reversed(range(len(tape))):
            u, v, F, G, minus = tape[k]
            l = adj[k + 1]
            if minus is not None:
                adj[minus] = (adj[minus] - l) % p
            for f, a in ((F, v), (G, u)):
                for t, (i, c) in enumerate(f):
                    adj[i] = (adj[i] + l * a * c) % p
                    if t:
                        row.append(l * a * V[i] % p)
        rows.append(row)
    return labels, len(rows[0]), rank(rows, p)


def search(m=12, r=128, p=257):
    for j, (prefix, widths, e) in enumerate(candidates(m, r), 1):
        labels, cols, d = verify(prefix, widths, p)
        if len(labels) != m + 1 or max(labels) != r:
            raise ArithmeticError("bad degree")
        if d == r + 1:
            print("trial", j, "prefix", prefix, "widths", widths, "cost lower bound", e)
            print("degree ceilings", labels)
            print("products", m, "degree", r, "columns", cols, "rank", d, "mod", p)
            return prefix, widths
    print("No matching witness found")
    return None


if __name__ == "__main__":
    if search(*map(int, argv[1:])) is None:
        raise SystemExit(1)
