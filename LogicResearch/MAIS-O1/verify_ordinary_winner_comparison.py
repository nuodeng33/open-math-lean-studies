"""Finite tests for ORDINARY-WINNER-COMPARISON.md. No generated PA files."""
from collections import Counter, defaultdict
from random import Random

from verify_ordinary_path_groups import PathTest
from verify_sparse_event_differences import active


def grouped(g, seq):
    out = defaultdict(list)
    for i, turn, here in seq:
        out[g.group[i]].append((i, turn, here))
    return out


def keys(trace):
    return [(i, turn) for i, turn, _ in trace]


def score_runs(g, v, stats):
    group = g.group[v]
    seen, ranks, runs = set(), {}, []
    def exit_word(key, length):
        assert key not in ranks
        ranks[key] = len(ranks)+1
        runs.append((length, ranks[key]))

    def visit(node):
        if node in seen:
            runs.append((g.size[node], len(ranks)))
            stats["pruned copies"] += 1
            return
        seen.add(node)
        if len(g.nodes[node]) == 3:
            exit_word((node, None), 1)
            return
        for t, child in enumerate(g.nodes[node]):
            if g.group[child] != group:
                exit_word((node, bool(t)), g.size[child])
            else:
                visit(child)
    visit(v)
    assert sum(n for n, _ in runs) == g.size[v]
    assert len(runs) <= 2*g.B+1
    return ranks, runs


def read_score(runs, position):
    for n, score in runs:
        if position < n:
            return score
        position -= n
    raise AssertionError("bad score position")


def leading_sum(terms, width):
    def trim(x):
        e = max(0, x.bit_length()-width)
        return x >> e, e

    u, e = 0, 0
    for term in terms:
        v, f = trim(term)
        coarse = max(e, f)
        u = (u >> (coarse-e))+(v >> (coarse-f))
        u, extra = trim(u)
        e = coarse+extra
        assert e == 0 or u.bit_length() == width
    return u << e


def local_trace(g, source, target, terms, stats):
    v, _, a = source[0]
    assert v == target[0][0]
    U, last, at = target[-1]
    T = sum(terms)
    assert a+T == target[0][2]
    s = g.level[v]
    w = g.w
    unit = 1 << (w+g.L+10)
    grid = lambda z: (z*unit) >> s
    d = g.d[v]
    if s >= 2*w:
        estimate = (a//d)*grid(d)
        stats["stretched"] += 1
    else:
        estimate = grid(a)
        stats["unit smaller than grid"] += int(grid(1) == 0)
    H = g.B+g.L+14
    approx = leading_sum(terms, H)
    assert 0 <= 256*(T-approx) < (1 << s)
    stats["rounded offsets"] += int(approx < T)
    if last is None:
        sign = 1
    else:
        child = g.nodes[U][int(last)]
        length = g.size[child]
        if 2*length <= g.size[U]:
            sign = -1 if last else 1
        else:
            offset = at-(g.size[U]-length if last else 0)
            sign = 1 if offset < (length+1)//2 else -1
    assert 4*(g.size[U]-at if sign == 1 else at) >= (1 << s)
    pt = estimate+grid(approx)+sign*(unit//8)
    node = v
    out = []
    for i in reversed(g.rows[g.group[v]]):
        if node != i:
            continue
        if node == U:
            out.append((node, last))
            break
        left, right = g.nodes[i]
        cut = grid(g.size[left])
        bit = pt >= cut
        out.append((node, bit))
        if bit:
            pt -= cut
        node = right if bit else left
    assert out == keys(target)
    return out


def small(rng, stats):
    for trial in range(30):
        g = PathTest(40, 2+trial % 6, rng, False, stats)
        root = max(range(len(g.nodes)), key=g.size.__getitem__)
        n = g.size[root]
        paths = [g.path(root, pos) for pos in range(n)]
        traces = [grouped(g, path) for path in paths]
        salts = {(i, t): rng.getrandbits(96) for i in range(len(g.nodes))
                 for t in (True, False, None)}

        def signature(steps):
            z = 0
            for key in steps:
                z ^= salts[key]
            return z

        # Exact images in place of parsing a shifted literal marker query.
        images = {}
        for G in range(len(g.rows)):
            images[G] = []
            for i, children in enumerate(g.nodes):
                salt = lambda bit: salts[i, bit] if g.group[i] == G else 0
                if len(children) == 3:
                    images[G].append([salt(None)])
                else:
                    images[G].append([x ^ salt(bit) for bit, ch in enumerate(children)
                                      for x in images[G][ch]])
            collision = {}
            for pos, tr in enumerate(traces):
                steps = keys(tr[G])
                sig = images[G][root][pos]
                assert sig == signature(steps)
                assert collision.setdefault(sig, steps) == steps
        records = [score_runs(g, v, stats) for v in range(len(g.nodes))]
        for _ in range(95):
            p = rng.randrange(n)
            q = rng.randint(p+1, n)
            mask = rng.randrange(16)
            x = next((i for i in range(p, q) if active(g.flat[root][i][0], mask)), None)
            if x is None:
                continue
            if p == x:
                stats["initial"] += 1
                continue
            # Fork given by the individual winner computation.
            k = next(i for (i, left, _), (_, right, _) in zip(paths[p], paths[x])
                     if left != right)
            K = g.group[k]
            child = g.nodes[k][1]
            z = next(i for i, e in enumerate(g.flat[child]) if active(e[0], mask))
            canonical = grouped(g, g.path(child, z))
            composite = {}
            for G in range(len(g.rows)):
                if G > K:
                    row = keys(traces[p][G])
                elif G < K:
                    row = keys(canonical[G])
                else:
                    row = [(v, bit) for v, bit in keys(traces[p][G]) if v > k]
                    row += [(k, True)]+keys(canonical[G])
                assert row == keys(traces[x][G])
                composite[G] = signature(row)

            for r in {p, x, q-1, rng.randrange(p, q)}:
                G = next((j for j in reversed(range(len(g.rows)))
                          if images[j][root][r] != composite[j]), None)
                if G is None:
                    stats["equal"] += 1
                    assert r == x
                    continue
                rx, rr = traces[x][G], traces[r][G]
                assert rx[0][0] == rr[0][0]
                if G > K:
                    answer = True
                    stats["above"] += 1
                elif G < K:
                    v = rx[0][0]
                    ranks, runs = records[v]
                    rank = ranks[keys(rx)[-1]]
                    assert rank == read_score(runs, rx[0][2])
                    answer = read_score(runs, rr[0][2]) >= rank
                    stats["below"] += 1
                else:
                    desc = local_trace(g, traces[p][G], rr, [r-p], stats)
                    answer = next(not a for (_, a), (_, b) in zip(keys(rx), desc) if a != b)
                    stats["inside"] += 1
                assert answer == (x < r)


def huge(rng, stats):
    for B in (4, 10, 24, 32, 40):
        for _ in range(3):
            g = PathTest(242, B, rng, True, stats)
            for v in range(12, len(g.nodes)):
                n = g.size[v]
                for _ in range(4):
                    p = rng.randrange(n-1)
                    T = rng.randint(1, n-1-p)
                    src = grouped(g, g.path(v, p))[g.group[v]]
                    dest = grouped(g, g.path(v, p+T))[g.group[v]]
                    # Any binary sum of <= m positive terms tests the
                    # canonical offset recurrence at the required accuracy.
                    terms = [1 << i for i in range(T.bit_length()) if T >> i & 1]
                    rng.shuffle(terms)
                    local_trace(g, src, dest, terms, stats)
                    stats["long traces"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    counts, random = Counter(), Random(804711)
    small(random, counts)
    huge(random, counts)
    for which in ("above", "inside", "below", "equal", "unit smaller than grid",
                  "pruned copies", "rounded offsets", "stretched"):
        assert counts[which] > 0, which
    print(dict(counts))
