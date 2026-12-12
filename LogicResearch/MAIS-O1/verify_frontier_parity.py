"""Finite checks of FRONTIER-PARITY.md, with four possible labels."""
from random import Random

from verify_reversed_anchor_parity import graph, parity_table, transformed


def labels(word):
    return sum(1 << z for z in set(word) if z >= 0)


def max_chain(masks):
    # A strict addition always yields a strictly larger integer mask.
    dp = {0: 0}
    for state in range(16):
        if state not in dp:
            continue
        for item in masks:
            new = state | item
            if state != new:
                dp[new] = max(dp.get(new, 0), dp[state]+1)
    return max(dp.values())


def solve(rng, edges, words, t, root, p):
    threshold = 1 << t
    frontier = {j for i, edge in enumerate(edges) if edge and len(words[i]) >= threshold
                for j in edge if len(words[j]) < threshold}
    bound = max_chain({labels(words[j]) for j in frontier})
    node, begin, path = root, 0, []
    while len(words[node]) >= threshold:
        left, right = edges[node]
        cut = begin+len(words[left])
        if p < cut:
            path.append((cut, right, node, begin+len(words[node])))
            node = left
        else:
            begin, node = cut, right
    short = words[node][p-begin:]
    suffix = words[root][p:]
    assert short+sum((words[r] for _, r, _, _ in path[::-1]), []) == suffix
    seen, keep = labels(short), []
    for cut, right, parent, end in reversed(path):
        new = labels(words[right]) & ~seen
        if new:
            keep.append((cut, right, parent, end))
            w = right
            while len(words[w]) >= threshold:
                l, r = edges[w]
                w = l if labels(words[l]) & new else r
            assert w in frontier and labels(words[w]) & new
            seen |= labels(words[right])
    assert len(keep) <= bound
    table = parity_table([rng.randrange(2) for _ in suffix])
    k = 1+len(table)
    readings = []
    for cut, right, parent, end in keep:
        image = transformed(edges, words, {parent}, table)[root]
        base = k*(len(words[root])-1-p-len(words[right]))+1
        assert end-cut == len(words[right])
        assert image[base:base+len(words[right])] == table[cut-p:end-p]
        readings.append((words[right], image[base:base+len(words[right])]))
    for mask in range(16):
        def first(pieces):
            return next((values[i] for word, values in pieces for i, z in enumerate(word)
                         if z >= 0 and mask & (1 << z)), None)
        assert first([(short, table)]+readings) == first([(suffix, table)])
    return len(keep), len(path)-len(keep), int(node == root)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    rng = Random(984206)
    tests = []
    for _ in range(60):
        edges, words = graph(rng)
        for t in range(1, 10):
            for _ in range(7):
                root = rng.randrange(7, len(words))
                tests.append(solve(rng, edges, words, t, root, rng.randrange(len(words[root]))))
    print("jobs, masks", len(tests), 16*len(tests))
    print("kept, skipped, short roots", tuple(map(sum, zip(*tests))))
