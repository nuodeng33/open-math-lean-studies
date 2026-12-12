"""Exact finite replay of ORDINARY-INTERVAL-WINNERS.md. No PA files."""
from collections import Counter
from random import Random
from types import SimpleNamespace

from verify_dynamic_shifted_tables import packing
from verify_ordinary_path_groups import PathTest
from verify_ordinary_winner_comparison import keys, leading_sum, local_trace, read_score, score_runs
from verify_sparse_event_differences import OFF, active


def ranges(a, b, D):
    n = min(b-a, D)
    return [(a+j*(b-a)//n, a+(j+1)*(b-a)//n) for j in range(n)]


def compare(g, root, p, x, T, fork, D, stats):
    """Only use child pieces of ancestors of the known fine fork group."""
    r = p+T
    initial = g.path(root, p)
    left, right = g.path(root, x), g.path(root, r)
    salt = lambda i, t: (3*i+(2 if t is None else int(t)))

    def fp(path):
        # Exact indicator fingerprints. The size proof uses compressed XOR keys.
        return sum(1 << salt(i, t) for i, t, _ in path)

    def inside(path, bounds):
        a, b = bounds
        return [t for t in path if a <= g.group[t[0]] < b]

    k = g.group[fork]
    a, b = 0, len(g.rows)
    while True:
        candidates = ranges(a, b, D)
        mismatches = [pair for pair in candidates
                      if fp(inside(left, pair)) != fp(inside(right, pair))]
        if not mismatches:
            stats["equal"] += 1
            assert x == r
            return 0
        a, b = max(mismatches)
        l, z = inside(left, (a, b)), inside(right, (a, b))
        assert l[0][0] == z[0][0]
        if a > k:
            stats["above"] += 1
            return -1
        if b <= k:
            v = l[0][0]
            proxy = SimpleNamespace(group={i: int(a <= j < b) for i, j in g.group.items()},
                                    size=g.size, nodes=g.nodes, B=len(g.nodes))
            ranks, runs = score_runs(proxy, v, stats)
            rank = ranks[keys(l)[-1]]
            assert rank == read_score(runs, l[0][2])
            stats["below"] += 1
            return -1 if read_score(runs, z[0][2]) >= rank else 1
        if b-a == 1:
            desc = local_trace(g, inside(initial, (a, b)), z, [T], stats)
            stats["inside"] += 1
            return next(1 if i else -1 for (_, i), (_, j) in zip(keys(l), desc) if i != j)
        stats["refinements"] += 1


def get_job(g, root, p, size):
    steps = g.path(root, p)
    word = g.flat[root]
    previous = {word[p][0]}-{OFF}
    siblings = {}
    for node, turn, pos in reversed(steps[:-1]):
        if turn:
            continue
        l, r = g.nodes[node]
        begin = g.size[l]-pos
        assert word[p+begin:p+begin+g.size[r]] == g.flat[r]
        labels = {s for s, _, _ in g.flat[r]}-{OFF}
        if begin < size:
            siblings[node] = begin, min(size, begin+g.size[r]), len(labels-previous)
        previous |= labels
    return g, root, p, word[p:p+size], siblings


def winner(job, mask):
    g, root, p, word, siblings = job
    t = next((i for i, a in enumerate(word) if active(a[0], mask)), None)
    if not t:
        return t, None
    k = next(i for i, (start, end, _) in siblings.items() if start <= t < end)
    return t, k


def marker_terms(job, mask, t, k):
    g, _, _, _, siblings = job
    a = g.group[k]
    initial = 1
    terms = []
    for i in siblings:
        if i == k:
            break
        l = g.size[g.nodes[i][1]]
        if g.group[i] < a:
            initial += l
        else:
            assert g.group[i] == a
            terms.append(l)
    j = g.nodes[k][1]
    off = next(p for p, v in enumerate(g.flat[j]) if active(v[0], mask))
    total = initial+sum(terms)+off
    assert total == t
    return total


def pair(g1, g2, rng, stats):
    x, y = [max(range(len(g.nodes)), key=g.size.__getitem__) for g in (g1, g2)]
    n = rng.randint(1, min(g1.size[x], g2.size[y]))
    p = rng.randint(0, g1.size[x]-n)
    q = rng.randint(0, g2.size[y]-n)
    X = get_job(g1, x, p, n)
    Y = get_job(g2, y, q, n)
    E = 1
    large = [[(k, s, e) for k, (s, e, fresh) in job[-1].items() if fresh > E]
             for job in (X, Y)]
    cross = {(k, h) for k, s, e in large[0] for h, u, v in large[1] if max(s, u) < min(e, v)}
    assert len(cross) <= sum(map(len, large))
    stats["overlap records"] += len(cross)
    for mask in range(16):
        a, k = winner(X, mask)
        b, h = winner(Y, mask)
        if not a or not b:
            continue
        sx, ex, fx = X[-1][k]
        sy, ey, fy = Y[-1][h]
        if fx > E and fy > E and (k, h) not in cross:
            result = -1 if ex <= sy else 1
            stats["disjoint"] += 1
        else:
            if fx > E and fy > E:
                assert (k, h) in cross
                stats["both large"] += 1
            if fy > E and fx <= E:
                T = marker_terms(X, mask, a, k)
                result = -compare(g2, y, q, q+b, T, h, 2, stats)
                stats["exchanged"] += 1
            else:
                T = marker_terms(Y, mask, b, h)
                result = compare(g1, x, p, p+a, T, k, 2, stats)
        assert result == (a > b)-(a < b)
        stats["orders"] += 1


def shifted_reads(rng, stats):
    """Check the shifted padded word, including repeats of the one low marker."""
    for _ in range(55):
        G, M = 6, 3
        jobs, R, N = rng.randint(2, 5), rng.randint(2, 6), rng.randint(2, 5)
        n = G*max(jobs, R)
        columns = [(rng.randrange(17), rng.randrange(17)) for _ in range(n)]
        # Each layer has the very same root lengths.
        lengths = [rng.randint(10, 18) for _ in range(jobs)]
        W = sum(lengths)
        H = W*N
        K = H+1
        U = [rng.randrange(2) for _ in range(H)]
        heights = [K*rng.randint(3, 5) for _ in range(n)]
        rows = [(rng.randrange(-20, H+20)+40, 40) for _ in range(n)]
        P, C0, C1, lr, lc = packing(heights, rows, columns)
        sources = []
        for height in heights:
            copies = height//K
            sources.append(U*copies+[0]*copies)

        def read(pos):
            if pos >= n*C1:
                assert pos < n*C1+N*W
                return 0
            col, rem = divmod(pos, C1)
            row, x = divmod(rem-lc[col][0], C0)
            if not 0 <= row < n:
                return 0
            x -= lr[row][0]
            return sources[row][x] if 0 <= x < heights[row] else 0

        for j in range(jobs):
            for z in range(M):
                slot = rng.randrange(R)
                marker = (C0+C1*R)*z+C1*slot
                for d in range(G//M):
                    g = d*M+z
                    row, col = j*G+g, g*R+slot
                    raw = rows[row][0]-rows[row][1]+columns[col][0]-columns[col][1]
                    for h in range(N):
                        pos = P+C0*j*G+(C0+C1*R)*d*M+h*W+marker
                        assert pos == P+C0*row+C1*col+h*W
                        value = read(pos)
                        if 0 <= raw+h*W < heights[row]:
                            assert value == sources[row][raw+h*W]
                            stats["valid shifted reads"] += 1
                            if raw < 0:
                                stats["negative base"] += 1


def long_terms(rng, stats):
    for _ in range(18):
        g = PathTest(170, 18, rng, True, stats)
        root = len(g.nodes)-1
        for _ in range(95):
            p = rng.randrange(g.size[root]-1)
            path = g.path(root, p)
            choices = [n for n, t, _ in path if t is False]
            k = rng.choice(choices)
            cutoff = g.group[k]
            earlier = [i for i in choices if i < k]
            low = 1+sum(g.size[g.nodes[i][1]] for i in earlier if g.group[i] < cutoff)
            mids = [g.size[g.nodes[i][1]] for i in earlier if g.group[i] == cutoff]
            tail = rng.randrange(g.size[g.nodes[k][1]])
            pos = next(u for i, _, u in path if i == k)
            T = g.size[g.nodes[k][0]]-pos+tail
            assert T == low+sum(mids)+tail
            H = 7+g.L+18
            canon = leading_sum([1 << t for t in range(tail.bit_length()) if tail >> t & 1], H)
            estimated = leading_sum([low, *mids, canon], H)
            assert 0 <= (T-estimated)*(1 << H) <= T*(2*len(g.nodes)+3)*4
            stats["rounded nonzero errors"] += int(T != estimated)
            stats["long positions"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    counts = Counter()
    random = Random(72451)
    for _ in range(35):
        first = PathTest(45, random.randint(2, 5), random, False, counts)
        second = PathTest(45, random.randint(2, 5), random, False, counts)
        for _ in range(40):
            pair(first, second, random, counts)
    shifted_reads(random, counts)
    long_terms(random, counts)
    for name in ("above", "inside", "below", "equal", "both large", "exchanged",
                 "rounded nonzero errors", "valid shifted reads", "negative base"):
        assert counts[name], name
    print(dict(counts))
