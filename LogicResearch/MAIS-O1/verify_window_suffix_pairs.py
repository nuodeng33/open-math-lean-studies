"""Replay local word windows and level-wise routing, using assertions."""
from collections import Counter
from random import Random

from verify_interval_rank_routing import route
from verify_sparse_event_differences import OFF, ON, active, literal


def xor(w):
    return sum(x[2] for x in w) % 2


class Layer:
    def __init__(self, prev):
        self.prev = prev
        self.word = []
        self.edges = []
        self.states = []
        self.cache = {}

    def add(self, word, edges):
        record = []
        pos = 0
        for kid, lo, hi in edges:
            w = self.prev.word[kid]
            assert 0 <= lo < hi <= len(w)
            end = pos+hi-lo
            assert w[lo:hi] == word[pos:end]
            record.append((pos, end, kid, lo, xor(word[:pos]) ^ xor(w[:lo])))
            pos = end
        assert len(edges) <= 4
        assert pos == len(word) if self.prev else len(word) <= 2
        self.edges.append(record)
        self.word.append(word)
        return len(self.word)-1

    def state(self, node, lo, hi):
        key = node, lo, hi
        if key in self.cache:
            return self.cache[key]
        assert 0 <= lo < hi <= len(self.word[node])
        children = []
        for j, (p, q, kid, left, _) in enumerate(self.edges[node]):
            a, b = max(p, lo), min(q, hi)
            if a < b:
                sub = self.prev.state(kid, left+a-p, left+b-p)
                children.append((j, sub))
        sid = len(self.states)
        self.states.append((node, lo, hi, children))
        self.cache[key] = sid
        return sid

    def solve(self, mask):
        self.hit, self.short = [], []
        for node, lo, hi, children in self.states:
            if self.prev:
                chosen = next((x for x in children if self.prev.hit[x[1]]), None)
                j, sub = chosen if chosen else children[0]
                self.short.append((node, j, sub))
                self.hit.append(chosen is not None)
            else:
                w = self.word[node]
                x = next((p for p in range(lo, hi) if active(w[p][0], mask)), None)
                self.short.append((x or 0, w[x or 0][1]))
                self.hit.append(x is not None)
            assert self.hit[-1] == any(active(t[0], mask) for t in self.word[node][lo:hi])


class Windows:
    def __init__(self, rng, h, count, stats):
        self.word = [[(a, rng.randrange(2), rng.randrange(2))]
                     for a in (OFF, ON, 0, 1, 2, 3)] + [[]]
        self.rule = [None]*len(self.word)
        for k in range(count):
            a = rng.randrange(len(self.word)) if k % 2 else len(self.word)-1
            b = rng.randrange(len(self.word)) if k % 2 == 0 else len(self.word)-1
            cut = rng.randrange(len(self.word[a])+1) if k % 3 == 0 else len(self.word[a])
            if cut+len(self.word[b]) > 400:
                b = rng.randrange(6)
            self.rule.append((a, cut, b))
            self.word.append(self.word[a][:cut]+self.word[b])
        self.layers = []
        self.stats = stats
        prev = None
        for s in range(h+1):
            layer = Layer(prev)
            size = 1 << s
            for i, w in enumerate(self.word):
                split = self.rule[i][1] if self.rule[i] else 0
                a, b = max(0, split-size), min(len(w), split+size)
                edges = []
                if s:
                    for u, v in ((a, split), (split, b)):
                        for p in range(u, v, size//2):
                            edges.append(self.locate(i, p, min(v, p+size//2), size//2))
                assert layer.add(w[a:b], edges) == i
            prev = layer
            self.layers.append(layer)
        self.top = Layer(prev)
        self.layers.append(self.top)
        self.size = 1 << h

    def locate(self, node, a, b, size):
        w = self.word[node][a:b]
        assert 0 < len(w) <= size
        while self.rule[node]:
            left, split, right = self.rule[node]
            if b <= split:
                node = left
            elif a >= split:
                a, b, node = a-split, b-split, right
            else:
                break
        cut = self.rule[node][1] if self.rule[node] else 0
        off = max(0, cut-size)
        assert off <= a < b <= cut+size
        assert self.word[node][a:b] == w
        return node, a-off, b-off

    def jobs(self, rng, n):
        out = []
        for j in range(n):
            roots = [rng.randrange(6, len(self.word)) for _ in range(2)]
            width = min(len(self.word[i]) for i in roots)
            sides = [self.word[i][len(self.word[i])-width:] for i in roots]
            seen = set()
            blocks = []
            for start in range(0, width, self.size):
                stop = min(width, start+self.size)
                labels = {t[0] for w in sides for t in w[start:stop]} - {OFF}
                if labels <= seen:
                    self.stats["skipped windows"] += 1
                    continue
                seen.update(labels)
                ids = []
                for root in roots:
                    a = len(self.word[root])-width+start
                    b = a+stop-start
                    link = self.locate(root, a, b, self.size)
                    node = self.top.add(self.word[root][a:b], [link])
                    ids.append(self.top.state(node, 0, b-a))
                blocks.append((ids, xor(sides[0][:start])))
            out.append((sides, blocks))
        edges = sum(len(r) for layer in self.layers for r in layer.edges)
        states = sum(len(layer.states) for layer in self.layers)
        assert states <= len(self.top.word)+(1+2*len(self.layers))*edges
        self.stats["states"] += states
        return out

    def check_boundaries(self):
        # Both boundary letters are followed even through full links.
        found = [set() for _ in self.layers]
        for s, layer in enumerate(self.layers):
            seeds = set()
            if layer is self.top:
                seeds.update((i, 0, len(w)) for i, w in enumerate(layer.word))
            else:
                for row in self.layers[s+1].edges:
                    seeds.update((kid, start, start+q-p)
                                 for p, q, kid, start, _ in row)
            for node, lo, hi in seeds:
                for x in (lo, hi-1):
                    i, a, b = node, lo, hi
                    for k in range(s, -1, -1):
                        assert a <= x < b
                        found[k].add((i, a, b))
                        if k:
                            p, q, i, left, _ = next(
                                e for e in self.layers[k].edges[i] if e[0] <= x < e[1])
                            a, b = max(a, p)-p+left, min(b, q)-p+left
                            x = x-p+left
        for layer, covered in zip(self.layers, found, strict=True):
            assert set(layer.cache) <= covered
            self.stats["covered by boundary paths"] += len(layer.cache)

    def solve(self, jobs, mask):
        for layer in self.layers:
            layer.solve(mask)
        chosen = []
        for sides, blocks in jobs:
            pair = next((x for x in blocks if any(self.top.hit[i] for i in x[0])), None)
            if pair:
                chosen.append((sides, *pair))
            else:
                assert literal(*sides, mask) == (False, xor(sides[0]))
                self.stats["miss"] += 1
        if not chosen:
            return
        ids = [i for _, pair, _ in chosen for i in pair]
        shifts = [0]*len(ids)
        for layer in reversed(self.layers[1:]):
            data = route(layer.short, ids)
            edges = route(layer.edges, [r[0] for r in data])
            for i, ((node, j, sid), row) in enumerate(zip(data, edges, strict=True)):
                start, _, _, lo, _ = row[j]
                shifts[i] += start-lo
                self.stats["negative shifts"] += start < lo
                ids[i] = sid
        leaves = route(self.layers[0].short, ids)
        req, vals = [], []
        for i, (sides, pair, bit) in enumerate(chosen):
            hits = [(shifts[k]+leaves[k][0], k % 2, leaves[k][1])
                    for k in (2*i, 2*i+1) if self.top.hit[pair[k % 2]]]
            x, side, payload = min(hits)
            if len(hits) == 2 and hits[0][0] == hits[1][0]:
                self.stats["tie"] += 1
            self.stats["right" if side else "left"] += 1
            req.append((self.top.states[pair[0]][0], x))
            vals.append(bit ^ payload)
        for layer in reversed(self.layers[1:]):
            edges = route(layer.edges, [node for node, _ in req])
            for i, row in enumerate(edges):
                _, x = req[i]
                p, _, kid, lo, correction = next(e for e in row if e[0] <= x < e[1])
                vals[i] ^= correction
                req[i] = (kid, x-p+lo)
        base = route(self.layers[0].word, [node for node, _ in req])
        for i, (sides, _, _) in enumerate(chosen):
            value = vals[i] ^ xor(base[i][:req[i][1]])
            assert literal(*sides, mask) == (True, value)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    stats = Counter()
    rng = Random(81996)
    for trial in range(24):
        data = Windows(rng, trial % 6, 25, stats)
        jobs = data.jobs(rng, 24)
        data.check_boundaries()
        for mask in range(16):
            data.solve(jobs, mask)
    assert min(stats[k] for k in ("left", "right", "tie", "miss", "negative shifts",
                                  "skipped windows")) > 0
    print(dict(stats))
