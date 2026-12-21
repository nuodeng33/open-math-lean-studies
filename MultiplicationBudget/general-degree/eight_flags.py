"""MF-25 degree 56: full history table, including nonmaximal cancellations.

Run with Python >= 3.10 and assertions. See EIGHT-FLAGS.md for the upper
proof and the identities ensuring exact output degree for every chart.
All indices in the proof are one-based among the root-gap survivors.
"""

from collections import Counter

from synthesize import direct, dp, histories, root_gap

P = 1009
ROOT = {*range(1, 14), 21}
PLANE = {15, 16, 19, 20, 26, 27, 33, 34, 50, 51}
HALF = {14}
NEW = {17, 18, 22, 23, 24, 36, 37, 45, 46}


def price(path):
    D = (1,)
    cost = 0
    for A, B, Z in path:
        (step,) = (h for a, b, z, h in dp.children(D, 0, 9) if (a, b, z) == (A, B, Z))
        D = tuple(sorted(D + (Z,), reverse=True))
        cost += step
    return cost + sum(d > 56 for d in D)


def compact(path):
    assert path[:2] == ((1, 1, 2), (2, 2, 4))
    return " ".join(
        f"{a}.{b}" + (f":{z}" if a + b != z else "") for a, b, z in path[2:]
    )


def evaluate(path, seed=42):
    # Straight-line graph over Z. Repeated products are always the second
    # copy of a pair. The two regular formulas below apply before that copy.
    # Build the graph once, then differentiate it at 57 evaluation points.
    ops = []
    params = []

    def new(op, a=0, b=0):
        ops.append((op, a, b))
        return len(ops) - 1

    def parameter():
        nonlocal seed
        seed = seed * 48271 % 2147483647
        params.append(new("p", seed % P))
        return params[-1]

    zero = new("c", 0)
    one = new("c", 1)
    x = new("x")

    def add(a, b):
        return new("+", a, b)

    def sub(a, b):
        return new("-", a, b)

    def mul(a, b):
        return new("*", a, b)

    W = {1: x}
    originals = {}

    def poly(A):
        t = zero
        for k, v in A.items():
            t = add(t, mul(W[k], v))
        return t

    def inputs(d):
        return {d: one, **{i: parameter() for i in W if i < d}}

    repeat = 0
    for a, b, z in path:
        t = a + b
        A, B = inputs(a), inputs(b)
        if t == z:
            assert t not in W
            originals[t] = (a, b, A, B)
            W[z] = mul(poly(A), poly(B))
            continue
        repeat += 1
        assert repeat == 1 and t in W
        u, v, F, G = originals[t]
        assert (u, v) == (a, b)
        # The dropped coordinate is ignored in the differential. The
        # highest lower pivot before the first product is h.
        h = max(i for i in W if i < a)
        if z < max(b + h, a + max(i for i in W if i < b)):
            assert a == b
            for i in sorted(W, reverse=True):
                if i < a and i + a > z:
                    B[i] = sub(add(F[i], G[i]), A[i])
                    if i + a == 2 * h:
                        B[i] = add(B[i], sub(mul(F[h], G[h]), mul(A[h], B[h])))
            assert 2 * h <= z or (a, h, z) in ((24, 16, 28), (12, 8, 14))
        W[z] = sub(mul(poly(A), poly(B)), W[t])
    assert repeat == 1 and max(W) == 56
    y = add(parameter(), poly({i: parameter() for i in W}))

    def row(point):
        vals = []
        for op, a, b in ops:
            if op == "x":
                val = point
            elif op in ("c", "p"):
                val = a
            elif op == "+":
                val = vals[a] + vals[b]
            elif op == "-":
                val = vals[a] - vals[b]
            else:
                val = vals[a] * vals[b]
            vals.append(val % P)
        d = [0] * len(ops)
        d[y] = 1
        for i in range(y, -1, -1):
            op, a, b = ops[i]
            if op == "*":
                d[a] = (d[a] + d[i] * vals[b]) % P
                d[b] = (d[b] + d[i] * vals[a]) % P
            elif op in ("+", "-"):
                d[a] = (d[a] + d[i]) % P
                d[b] = (d[b] + (1 if op == "+" else -1) * d[i]) % P
        return [d[j] for j in params]

    return dp.rank([row(i) for i in range(57)], P)


def main():
    rows = dp.scan({8: 56}, 45000, verbose=False)
    assert len(rows) == 38 and all(row[:2] == (8, 56) for row in rows)
    allpaths = [p for row in rows for p in histories(row)]
    paths = [p for p in allpaths if not root_gap(p, 56)]
    assert len(set(allpaths)) == len(allpaths) == 58 and len(paths) == 57
    counts = Counter()
    for i, path in enumerate(paths, 1):
        slack = 9 - price(path)
        assert slack == {2: 1, 3: 1, 4: 2, 5: 1}.get(i, 0)
        if i in ROOT:
            tag = "seventh"
        elif i in PLANE:
            tag = "plane"
        elif i in HALF:
            tag = "half"
        else:
            assert direct(path) == (i not in NEW)
            assert evaluate(path) == 57
            tag = "lower" if i in NEW else "direct"
        counts[tag] += 1
        print(f"{i:02} {slack} {tag:7} {compact(path)}")
    assert counts == {"seventh": 14, "plane": 10, "half": 1, "direct": 23, "lower": 9}
    print("57 paths, 25 exclusions, 32 full ranks modulo", P)
    print("PASS")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    main()
