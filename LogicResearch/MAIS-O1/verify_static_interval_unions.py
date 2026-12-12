"""Finite replay for STATIC-INTERVAL-UNIONS.md. Python 3, assertions on."""
from collections import Counter
from itertools import product
from random import Random

from verify_interval_rank_routing import descent, pieces
from verify_rank_map_decisions import Grammar, first_list
from verify_sampled_paths import pivots


def build(g, intervals, s, t, stats):
    lengths = list(map(len, g.word))
    parts = [pieces(g.edges, lengths, *key) for key in intervals]
    tops = [[(i, False) for i, _, _ in reversed(seq)] for _, seq in parts]
    selected = pivots(tops, s)
    suffix = {}
    for i in selected:
        a, cut, _ = g.edges[i]
        suffix[i] = first_list(g.word[a][:cut][::-1])
    prefix = {}
    out = []
    for (node, p, q), (token, seq) in zip(intervals, parts):
        top = []
        query = None
        for i, start, size in reversed(seq):
            a, cut, b = g.edges[i]
            top.append((b, size))
            prefix[b, size] = descent(g, b, size-1)
            if size < lengths[b]:
                stats["clipped prefixes"] += 1
            if i in selected:
                # The relevant suffix ends at the original left cut,
                # which need not be the end of the left child.
                width = start-p
                assert 0 < width <= cut
                assert g.word[a][cut-width:cut] == g.word[node][p:start]
                tail = first_list(g.word[a][cut-width:cut][::-1])
                assert suffix[i][:len(tail)] == tail
                query = (i, len(tail))
                stats["suffix wires"] += 1
                stats["strict left cuts"] += cut < lengths[a]
                stats["strict suffixes"] += width < cut
                break
        if query is None:
            assert len(seq) < s
            stats["empty" if token is None else "terminal"] += 1
        assert len(top) <= s
        out.append((top, query, token))
    for edge in g.edges:
        if edge and edge[1]:
            a, cut, _ = edge
            prefix[a, cut] = descent(g, a, cut-1)
    chosen = pivots(list(prefix.values()), t)
    ranks = {i: first_list(g.word[i]) for i in chosen}
    return out, prefix, ranks, suffix


def check_one(g, intervals, prepared, t, active, stats):
    out, prefix, ranks, suffix = prepared
    branch, hits = [], []
    first = {i: next((j for j, x in enumerate(row) if x in active), len(row))
             for i, row in ranks.items()}

    def compare(node, size):
        for j, (i, turn) in enumerate(prefix[node, size]):
            assert j < t and i == node
            if not hits[i]:
                return False
            if i in ranks:
                stats["rank tests"] += 1
                return first[i] < len(first_list(g.word[i][:size]))
            if turn != branch[i]:
                return turn
            a, cut, b = g.edges[i]
            node = b if turn else a
            if turn:
                size -= cut
        assert g.edges[node] is None and size == 1
        return hits[node]

    for i, edge in enumerate(g.edges):
        if edge is None:
            hits.append(bool(g.word[i]) and g.word[i][0][0] in active)
            branch.append(None)
        else:
            a, cut, b = edge
            left = bool(cut) and compare(a, cut)
            hits.append(left or hits[b])
            branch.append(not left)
    tests = {k: compare(*k) for k in prefix}
    scan = {}
    for i, row in suffix.items():
        vals = [False]
        for x in row:
            vals.append(vals[-1] or x in active)
        scan[i] = vals
    for (node, p, q), (top, query, token) in zip(intervals, out):
        start = (scan[query[0]][query[1]] if query is not None
                 else token is not None and hits[token])
        value = start or any(tests[k] for k in top)
        assert value == any(x in active for x, _ in g.word[node][p:q])
        stats["interval-mask comparisons"] += 1


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    stats = Counter()
    rng = Random(81267)
    for j in range(24):
        g = Grammar()
        g.terminal(empty=True)
        g.terminal()
        for i in range(4):
            g.terminal(i)
        node = 2
        for k in range(20):
            # Deliberate nested clipping, also repeated and empty children.
            a, b = node, rng.randrange(len(g.word))
            if k % 5 == 0:
                a, b = b, a
            n = len(g.word[a])
            cut = rng.randrange(n+1) if k % 3 == 0 else n
            if cut+len(g.word[b]) > 65:
                b = rng.randrange(2, 6)
            node = g.join(a, cut, b)
        intervals = [(i, p, q) for i, w in enumerate(g.word)
                     for p in range(len(w)+1) for q in range(p, len(w)+1)]
        s, t = 1+j%4, 2+j%3
        prepared = build(g, intervals, s, t, stats)
        for mask in product((False, True), repeat=4):
            active = {i for i, bit in enumerate(mask) if bit}
            check_one(g, intervals, prepared, t, active, stats)
    assert min(stats[k] for k in ("suffix wires", "strict left cuts",
               "strict suffixes", "rank tests", "clipped prefixes",
               "terminal", "empty")) > 0
    print(dict(stats))


if __name__ == "__main__":
    main()
