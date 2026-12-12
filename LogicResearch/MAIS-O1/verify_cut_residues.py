"""Finite addition-only graph reconstruction for CUT-RESIDUES.md."""
from collections import Counter
from random import Random

stats = Counter()
rng = Random(460067)


def replay(graph, targets, stride, barriers, depth_bound=None):
    m = len(graph)
    counts, values = [], []
    for i, rule in enumerate(graph):
        if rule is None:
            values.append(i)
            counts.append(1)
        else:
            l, r, sign = rule
            values.append(values[l]+sign*values[r])
            counts.append(1 if i in barriers else counts[l]+counts[r])
    d = (max(counts)-1).bit_length()
    if depth_bound is not None:
        assert d <= depth_bound
    D = d+m.bit_length()
    built = [0, 1]

    def add(l, r):
        assert min(l, r) >= 0 and max(l, r) < len(built)
        i = len(built)
        built.append(built[l]+built[r])
        return i

    powers = [1]
    for _ in range(3*m):
        powers.append(add(powers[-1], powers[-1]))
    fixed = {}
    for j in barriers | {0, 1}:
        x = abs(values[j])
        lo, hi = 0, 1
        for i in range(1, 3*m+1):
            if (x >> (i-1)) & 1:
                lo = add(lo, powers[i-1])
            else:
                hi = add(hi, powers[i-1])
            if i % stride == 0:
                fixed[j, i] = (lo, hi) if values[j] >= 0 else (hi, lo)
                assert built[lo] == x % (1 << i)
                assert built[hi]+built[lo] == 1 << i
    cache = {}

    def lift(e):
        if e in cache:
            return cache[e]
        pairs = []
        for i, node in enumerate(graph):
            if (i, e) in fixed:
                pair = fixed[i, e]
            else:
                l, r, sign = node
                u, v = pairs[l], pairs[r][::sign]
                pair = (add(u[0], v[0]), add(u[1], v[1]))
            pairs.append(pair)
            for ch, s in zip(pair, (1, -1)):
                assert built[ch] <= counts[i] << e
                assert not (built[ch]-s*values[i]) % (1 << e)
        cache[e] = pairs
        return pairs

    for query in targets:
        y = sum(s*values[i] for i, s in query)
        if y < 0:
            y = -y
            query = [(i, -s) for i, s in query]
        assert len(query) <= m and y.bit_length() <= 3*m
        h = y.bit_length()
        e = max(0, h-1-D)//stride*stride
        node = 0
        if e:
            pairs = lift(e)
            for i, s in query:
                node = add(node, pairs[i][int(s < 0)])
            stats["positive exponent"] += 1
            stats["noncanonical lift"] += built[node] >= 1 << e
        gap = y-built[node]
        assert 0 <= gap and not gap % (1 << e)
        assert h-e <= D+stride+1
        for i in range(e, h):
            if (gap >> i) & 1:
                node = add(node, powers[i])
        assert built[node] == y
        stats["severe cancellations"] += any(abs(values[i]) > (y+1)*2**50 for i, _ in query)
        stats["outputs"] += 1
    assert all(x >= 0 for x in built)
    stats["addition nodes"] += len(built)-2


def check():
    for _ in range(45):
        graph = [None, None]
        for i in range(2, 180):
            l = i-1
            r = rng.choice((i-1, i-1, i-2, max(0, i-rng.randint(1, 12))))
            graph.append((l, r, rng.choice([1, 1, 1, 1, -1]) if r != l else 1))
        for i in range(180, 235):
            graph.append((rng.randrange(2, 145), 179, -1))
        m = len(graph)
        u = rng.randint(14, 28)
        cuts = []
        span = 0
        for offset in range(u):
            crossing = []
            for i in range(2, m):
                for j in graph[i][:2]:
                    if not offset:
                        span += i-j
                    if (i+offset)//u != (j+offset)//u:
                        crossing.append(j)
            cuts.append(crossing)
        cut = min(cuts, key=len)
        assert u*len(cut) <= span
        requests = [[(i, 1)] for i in range(m)]
        requests.extend([[(i, 1), (179, 1)] for i in range(180, 235)])
        for _ in range(45):
            requests.append([(rng.randrange(m), rng.choice((1, -1)))
                             for _ in range(rng.randint(1, m//3))])
        replay(graph, requests, rng.randint(6, 25), set(cut), u)
    assert all(stats[k] for k in ("positive exponent", "noncanonical lift", "severe cancellations"))
    print(dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check()
