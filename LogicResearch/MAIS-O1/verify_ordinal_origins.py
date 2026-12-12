"""Ordinal-origin pruning and the cross-parity overlay. Small exact checks."""
from collections import Counter, defaultdict
from random import Random

from verify_literal_pair_formulas import compile_pair, evaluate
from verify_sparse_event_differences import active, OFF


def tree(graph, lengths, root, cap, reverse, stats):
    found = defaultdict(list)
    calls = 0

    def walk(i, origin):
        nonlocal calls
        calls += 1
        if cap and len(found[i]) == cap:
            stats["pruned"] += 1
            return
        found[i].append(origin)
        if graph[i]:
            a, b = graph[i]
            order = [(a, origin), (b, origin+lengths[a])]
            for k, j in order[::-1] if reverse else order:
                walk(k, j)

    walk(root, 0)
    if cap:
        assert calls <= 1+2*len(graph)*cap
    return found


def checks(rng, stats):
    graph = [None]*4
    lengths = [1]*4
    for i in range(4, 22):
        a = i-1
        b = rng.randrange(i)
        if lengths[a]+lengths[b] > 400:
            b = 0
        graph.append((a, b))
        lengths.append(lengths[a]+lengths[b])
    for root in (16, 19, 21):
        full = tree(graph, lengths, root, 0, False, stats)
        for R in (1, 2, 4):
            for reverse in (False, True):
                table = tree(graph, lengths, root, R, reverse, stats)
                for i, visits in full.items():
                    expected = visits[::-1][:R] if reverse else visits[:R]
                    assert table[i] == expected
                    for origin in expected:
                        j, offset = root, 0
                        path = [(root, 0)]
                        while j != i:
                            a, b = graph[j]
                            if origin < offset+lengths[a]:
                                j = a
                            else:
                                offset += lengths[a]
                                j = b
                            path.append((j, offset))
                        assert offset == origin
                        pivot, base = rng.choice(path)
                        sub = tree(graph, lengths, pivot, R, reverse, stats)
                        assert origin-base in sub[i]
                        stats["occurrences"] += 1


def overlays(rng, stats):
    for _ in range(84):
        n = rng.randrange(1, 24)
        p, q = rng.randrange(12), rng.randrange(12)
        flips = [rng.randrange(2) for j in range(p+n+3)]
        Y = [rng.randrange(4) for j in range(q+n+5)]
        X = [(OFF, 0, f) for f in flips]
        blank = (OFF, 0, 0)
        start = q
        while start < q+n:
            stop = min(q+n, start+rng.randrange(1, 9))
            local = Y[start:stop]
            # Signed shift (p + start) - q, keeping the two parts.
            a, b = p+start, q
            left = [blank]*b+X+[blank]*(a+len(local))
            right = [blank]*a+[(x, 0, 0) for x in local]+[blank]*(b+len(X))
            hit, value = compile_pair(left, right)
            for mask in range(16):
                indices = [j for j, key in enumerate(local) if active(key, mask)]
                assert evaluate(hit, mask) == bool(indices)
                if indices:
                    pos = p+start-q+indices[0]
                    bit = evaluate(value, mask) ^ (sum(flips[:p]) % 2)
                    assert bit == sum(flips[p:pos]) % 2
                    stats["hits"] += 1
                    stats["multiple"] += len(indices) > 1
                else:
                    stats["misses"] += 1
            start = stop


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    stats = Counter()
    rng = Random(13917)
    for j in range(20):
        checks(rng, stats)
    overlays(rng, stats)
    print(dict(stats))
