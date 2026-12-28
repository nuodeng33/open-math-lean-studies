"""Read chambers.json. Reconstruct both optimal DAGs and all 491 profiles.
Usage: python -B verify_dag.py [path/to/chambers.json]. No generated files.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json
import sys


source = (Path(sys.argv[1]) if len(sys.argv) > 1 else
          Path(__file__).resolve().parents[1] / "结构竞态与霍奇几何" / "chambers.json")
data = json.loads(source.read_text(encoding="utf-8"))
triples = data["triples"]
ALL = (1 << 35) - 1
S, D = 0x1b649b3c6, 0x649b64c39
assert S ^ D == ALL
C = {u for bits, zero in data["edges"] for u in (bits, bits | zero)}
G = {u: {} for u in C}
for bits, zero, star in data["vertices"]:
    adjacent = {u for u in C if u & ~zero == bits}
    assert adjacent == set(star)
    for u, v in combinations(adjacent, 2):
        f = u ^ v
        z = f if f.bit_count() == 1 else zero
        assert G[u].get(v, z) == z
        G[u][v] = G[v][u] = z
assert len(C) == 982 and sum(map(len, G.values())) == 9520
assert all(G[ALL ^ u][ALL ^ v] == z for u in C for v, z in G[u].items())


def bit(k):
    return 1 << triples.index(str(k))


def flips(path, k, contact=False):
    return tuple(i for i, (u, v) in enumerate(zip(path, path[1:]), 1)
                 if (G[u][v] if contact else u ^ v) & bit(k))


def cost(path):
    pairs = list(zip(path, path[1:]))
    return sum(G[u][v].bit_count() for u, v in pairs), sum((u ^ v).bit_count() for u, v in pairs)


def reverse(path):
    return tuple(ALL ^ v for v in path[::-1])


def layers(start, use_cost=True, blocked=0):
    weights = [{start: 0}]
    counts = [{start: 1}]
    for i in range(18):
        w, c = {}, {}
        for u, a in weights[i].items():
            for v, z in G[u].items():
                if (u ^ v) & (u ^ start) & blocked:
                    continue
                val = a + (z.bit_count() if use_cost else 0)
                if val < w.get(v, 999):
                    w[v], c[v] = val, 0
                if val == w[v]:
                    c[v] += counts[i][u]
        weights.append(w)
        counts.append(c)
    return weights, counts


def examine(n, k, count, sizes, split, anchor):
    weighted = n == 18
    w, c = layers(S, weighted)
    back, _ = layers(D, weighted)
    assert all(D not in row for row in w[:17])
    assert c[n][D] == count
    if weighted:
        assert (w[17][D], w[18][D]) == (46, 42)
    nodes = [sorted(v for v, a in w[i].items()
                    if a + back[n-i].get(v, 999) == w[n][D]) for i in range(n+1)]
    links = [[(u, v) for u in nodes[i] for v in nodes[i+1] if v in G[u]
              and w[i][u] + (G[u][v].bit_count() if weighted else 0) + back[n-i-1][v] == w[n][D]]
             for i in range(n)]
    assert (sum(map(len, nodes)), sum(map(len, links))) == sizes
    paths = {(S,)}
    for link in links:
        paths = {p + (v,) for p in paths for u, v in link if u == p[-1]}
    assert len(paths) == count and all(p[-1] == D for p in paths)
    first = {p for p in paths if p[split] == anchor}
    second = set(map(reverse, first))
    assert first | second == paths and not first & second
    left = [sorted(set(v)) for v in zip(*first)]
    right = [sorted(set(v)) for v in zip(*second)]
    assert all(set(a).isdisjoint(b) for a, b in zip(left[1:-1], right[1:-1]))
    print(n, "moves, nodes/edges", sizes, "paths", count)
    timing = Counter(flips(p, k) for p in paths)
    print("flip times", k, sorted(timing.items()))
    print("minimal touch times", k, sorted(Counter(flips(p, k, True) for p in paths).items()))
    if n == 17:
        assert len(timing) == 8 and set(timing.values()) == {324}
        assert all(len(x) == 5 for x in timing)
        assert sum(cost(p) == (46, 39) for p in paths) == 8
    else:
        assert len(timing) == 4 and set(timing.values()) == {8}
        assert all(len(x) == 3 for x in timing)
        assert Counter(cost(p) for p in paths) == {(42, 37): 16, (42, 39): 16}
        assert all(len(flips(p, 367)) == 1 for p in paths)
    print("First channel. Row i lists its chambers and their successor masks in row i+1.")
    for i, row in enumerate(left):
        masks = [] if i == n else [sum(1 << j for j, v in enumerate(left[i+1])
                                       if (u, v) in links[i]) for u in row]
        print(i, " ".join(f"{u:x}" for u in row), masks)
    cuts = [i for i in range(n+1) if len(left[i]) == 1]
    product = 1
    for a, b in zip(cuts, cuts[1:]):
        block = {p[a:b+1] for p in first}
        product *= len(block)
        print(a, b, "choices", len(block), "costs", sorted(Counter(map(cost, block)).items()),
              "flip times", sorted({tuple(t+a for t in flips(p, k)) for p in block}))
    assert 2 * product == len(paths)


def profile(start):
    # The reverse distance to the opposite chamber is dist[ALL ^ u].
    ordered = [start]
    dist, counts = {start: 0}, {start: 1}
    for u in ordered:
        for v in G[u]:
            if v not in dist:
                ordered.append(v)
                dist[v], counts[v] = dist[u]+1, 0
            if dist[v] == dist[u]+1:
                counts[v] += counts[u]
    end = start ^ ALL
    n = dist[end]
    assert counts[end] == data["stats"][str(start)][5] and counts[end] % 2 == 0
    nodes = [v for v in ordered if dist[v] + dist[v ^ ALL] == n]
    graph = {v: set() for v in nodes if v != start and v != end}
    frequencies = {v: [0]*(n+1) for v in nodes}
    frequencies[start][0] = ALL
    # Bit k is present in entry j iff some shortest prefix flips k exactly j times.
    for u in nodes:
        for v in G[u]:
            if v in frequencies and dist[v] == dist[u]+1:
                if u in graph and v in graph:
                    graph[u].add(v)
                    graph[v].add(u)
                for j in range(dist[u]+1):
                    mask = frequencies[u][j]
                    frequencies[v][j] |= mask & ~(u ^ v)
                    frequencies[v][j+1] |= mask & (u ^ v)
    seen, blocks = set(), 0
    for v in graph:
        if v not in seen:
            seen.add(v)
            blocks += 1
            q = [v]
            for u in q:
                for t in graph[u] - seen:
                    seen.add(t)
                    q.append(t)
    seq = frequencies[end]
    mx = max(next(j for j, mask in enumerate(seq) if mask & (1 << k)) for k in range(35))
    if mx >= 5:
        labels = {triples[k] for k in range(35) if not (seq[1] | seq[3]) & (1 << k)}
        assert labels == {"367"} and [i for i, mask in enumerate(seq) if mask & bit(367)] == [5]
        print("forced five", hex(start), n, counts[end])
    return n, mx, blocks, counts[end]


def main():
    examine(17, 367, 2592, (62, 106), 5, 0x1fef9bf9c)
    examine(18, 346, 32, (50, 58), 1, 0x1b649b2c6)
    for blocked, target in [((346,), (43, 4)), ((346, 367), (45, 24))]:
        w, c = layers(S, True, sum(map(bit, blocked)))
        assert min(t.get(D, 999) for t in w) == target[0]
        assert (w[18][D], c[18][D]) == target
        print("single flips required", blocked, target)
    profiles = [profile(u) for u in sorted(C) if u < (u ^ ALL)]
    assert len(profiles) == 491
    length, force, blocks, counts = zip(*profiles)
    assert Counter(length) == {16: 88, 17: 214, 18: 167, 19: 22}
    assert Counter(force) == {1: 395, 3: 91, 5: 5}
    assert Counter(blocks) == {1: 98, 2: 388, 4: 5}
    print("491 pairs", Counter(length), Counter(force), Counter(blocks), min(counts), max(counts))
    print("PASS")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    main()
