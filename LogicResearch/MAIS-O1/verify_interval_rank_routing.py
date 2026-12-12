"""Finite checks of interval routing on prefix-truncated stream grammars.

Run with Python 3 and assertions enabled. Small block sizes force the near,
far, boundary and exceptional cases. The oracle scans the actual expanded
slices, except for the last test, which uses lengths only. No PA proof files.
"""
from collections import Counter
from itertools import combinations, product
from random import Random

from verify_rank_map_decisions import Grammar, Monotone, PackedTable, first_list, parity


def pieces(edges, lengths, root, p, q):
    """Return the token at p and contributing (turn, start, length) triples."""
    assert 0 <= p <= q <= lengths[root]
    if p == q:
        return None, []
    left, end = 0, q
    siblings = []
    while edges[root] is not None:
        a, cut, b = edges[root]
        split = left + cut
        assert left <= p < end <= left + lengths[root]
        if p < split:
            # end includes clipping by all the ancestors, as well as q.
            if split < end:
                assert 0 < end-split <= lengths[b]
                siblings.append((root, split, end-split))
            end = min(end, split)
            root = a
        else:
            left = split
            root = b
    assert left == p and lengths[root] == 1
    siblings.reverse()
    cursor, previous = p+1, -1
    for i, start, size in siblings:
        assert i > previous and start == cursor
        cursor += size
        previous = i
    assert cursor == q
    return root, siblings


def preceding_lengths(edges, h):
    """At L_h-1 inside h's left child, record offsets on right turns."""
    node, length, _ = edges[h]
    assert length > 0
    pos = length - 1
    out = {}
    while edges[node] is not None:
        a, cut, b = edges[node]
        if pos < cut:
            node = a
        else:
            pos -= cut
            out[node] = pos+1
            node = b
    assert pos == 0
    return out


def descent(g, node, pos):
    flags = []
    while g.edges[node]:
        a, cut, b = g.edges[node]
        flags.append((node, pos >= cut))
        if pos >= cut:
            pos -= cut
            node = b
        else:
            node = a
    assert pos == 0 and g.word[node]
    return flags


def validate(g, root, turns):
    """Replay a spliced path. Explicitly check every individual left cut."""
    pos = odd = 0
    node = root
    for i, right in turns:
        assert node == i
        node = g.edges[i][2 if right else 0]
    assert g.edges[node] is None and g.word[node]
    for i, right in reversed(turns):
        if right:
            pos += g.edges[i][1]
            odd ^= g.pref_parity[i]
        else:
            assert pos < g.edges[i][1]
    assert g.word[node][0] == g.word[root][pos]
    return pos, odd, g.word[node][0]


def boundary(g, node, end):
    if end == 0:
        return 0
    pos, odd, (_, flip) = validate(g, node, descent(g, node, end-1))
    assert pos+1 == end
    return odd ^ flip


class PromiseRank:
    """Coarse boundaries with a packed Patricia trie for each block."""
    def __init__(self, keys, group):
        assert keys == sorted(set(keys)) and group >= 1
        self.group, self.n = group, len(keys)
        self.bit_width = max(1, max(keys, default=0).bit_length().bit_length())
        self.index_width = (2*group-1).bit_length()
        self.stride = 1+self.bit_width+2*self.index_width
        self.starts = keys[::group]
        rows = []
        for start in range(0, len(keys), group):
            part = keys[start:start+group]
            slots = []

            def build(lo, end):
                index = len(slots)
                slots.append(0)
                if end-lo == 1:
                    data = 1 | (lo << 1)
                else:
                    split = (part[lo] ^ part[end-1]).bit_length()-1
                    mid = next(i for i in range(lo+1, end) if part[i] >> split & 1)
                    left, right = build(lo, mid), build(mid, end)
                    data = (left | (right << self.index_width)) << self.bit_width
                    data = 2*(data | split)
                assert data < 1 << self.stride
                slots[index] = data
                return index

            assert build(0, len(part)) == 0 and len(slots) == 2*len(part)-1
            rows.append(sum(x << (j*self.stride) for j, x in enumerate(slots)))
        self.rows = PackedTable(rows, 2)

    def rank(self, key):
        # No comparison with a stored leaf key. The caller must ensure membership.
        block = sum(first <= key for first in self.starts)-1
        assert block >= 0
        start = block*self.group
        row = self.rows[block]
        node = 0
        for _ in range(self.group):
            info = (row >> (node*self.stride)) & ((1 << self.stride)-1)
            if info & 1:
                return start+(info >> 1)+1
            bit = (info >> 1) & ((1 << self.bit_width)-1)
            offset = 1+self.bit_width+((key >> bit) & 1)*self.index_width
            node = (info >> offset) & ((1 << self.index_width)-1)
        raise AssertionError("trie did not terminate")


def bitonic(records):
    """Fixed compare/exchange network. The first three fields are the key."""
    n = len(records)
    swaps = []
    if n < 2:
        return records[:], swaps
    size = 1 << (n-1).bit_length()
    pad = (max(r[0] for r in records)+1, 0, 0, 0)
    out = records + [pad]*(size-n)
    k = 2
    while k <= size:
        gap = k//2
        while gap:
            for i in range(size):
                j = i ^ gap
                if j > i:
                    descending = bool(i & k)
                    if (out[i][:3] > out[j][:3]) != descending:
                        out[i], out[j] = out[j], out[i]
                        swaps.append((i, j))
            gap //= 2
        k *= 2
    assert out[:n] == sorted(records, key=lambda a: a[:3])
    return out, swaps


def route(values, requests):
    """One source per address, many reads, then restore the original job order."""
    assert values and all(0 <= j < len(values) for j in requests)
    source = [(addr, 0, 0, v) for addr, v in enumerate(values)]
    reads = [(addr, 1, i, 0) for i, addr in enumerate(requests)]
    records, swaps = bitonic(source + reads)
    labels = []
    for addr, kind, _, value in records:
        if kind == 0:
            key, latest = addr, value
        assert key == addr
        labels.append(latest)
    for i, j in reversed(swaps):
        labels[i], labels[j] = labels[j], labels[i]
    out = labels[len(values):len(values)+len(requests)]
    assert out == [values[i] for i in requests]
    return out


class Index:
    def __init__(self, g, block):
        self.g, self.block = g, block
        self.lens = list(map(len, g.word))
        self.span = block*block
        self.base = len(g.word)+1  # larger than any first-occurrence rank
        self.right = [edge[2] if edge else None for edge in g.edges]
        self.near = {}
        self.positions = []
        for word in g.word:
            positions = {}
            for j, (x, _) in enumerate(word):
                if x is not None:
                    positions.setdefault(x, j)
            self.positions.append(list(positions.values()))
        self.stats = Counter()
        for h, edge in enumerate(g.edges):
            if edge and edge[1]:
                # Depends only on the grammar. No job boundary occurs here.
                for i, size in preceding_lengths(g.edges, h).items():
                    if h-i <= self.span:
                        self.near[i, h] = self.threshold(i, size)

    def threshold(self, i, size):
        right = self.right[i]
        assert right is not None and 0 < size <= self.lens[right]
        return len(first_list(self.g.word[right][:size]))

    def prepare(self, active):
        self.active = active
        self.ranks = self.g.evaluate(active)
        self.hit = {(i, h): self.fires(i, c) for (i, h), c in self.near.items()}
        self.local = {}
        for base in range(0, len(self.g.word), self.block):
            for mask in range(1, 1 << self.block):
                entries = [base+j for j in range(self.block) if mask >> j & 1]
                # Invalid combinations are permitted to have arbitrary answers.
                self.local[base, mask] = next(
                    (i for i, h in zip(entries, entries[1:]) if self.hit.get((i, h))), None)

    def fires(self, i, c):
        return 0 < self.ranks[self.right[i]] <= c


class Interval:
    def __init__(self, index, root, p, q, group=4):
        self.index = index
        g = index.g
        self.root, self.p, self.q = root, p, q
        self.start_path = descent(g, root, p) if p < q else []
        self.base_odd = boundary(g, root, p)
        self.total = boundary(g, root, q) ^ self.base_odd
        self.word = g.word[root][p:q]
        leaf, turns = pieces(g.edges, index.lens, root, p, q)
        self.initial = g.word[leaf][0][0] if leaf is not None else None
        reconstructed = g.word[leaf][:] if leaf is not None else []
        self.blocks = []
        keys, seen, far = [], set(), 0
        if self.initial is not None:
            keys.append(0)
            seen.add(self.initial)
        for j, (i, start, size) in enumerate(turns):
            h = turns[j+1][0] if j+1 < len(turns) else None
            if h is not None:
                # An independent check even on far gaps, for the replay only.
                assert preceding_lengths(g.edges, h)[i] == size
            else:
                assert start+size == q
            base = (i//index.block)*index.block
            if not self.blocks or base != self.blocks[-1][0]:
                self.blocks.append([base, 0, None])
            block = self.blocks[-1]
            block[1] |= 1 << (i-base)
            if h is None or h >= base+index.block:
                assert block[2] is None
                if h is not None and h-i <= index.span:
                    index.stats["near boundary"] += 1
                    block[2] = (i, h, None)
                else:
                    far += h is not None
                    index.stats["far" if h is not None else "top"] += 1
                    block[2] = (i, h, index.threshold(i, size))
            else:
                assert (i, h) in index.near
                index.stats["internal"] += 1
            prefix = g.word[index.right[i]][:size]
            reconstructed.extend(prefix)
            for rank, label in enumerate(first_list(prefix), 1):
                if label not in seen:
                    keys.append((i+1)*index.base+rank)
                    seen.add(label)
                else:
                    index.stats["duplicate label"] += 1
        assert far*index.span <= len(g.word)
        assert reconstructed == self.word
        assert self.total == parity(self.word)
        self.lookup = PromiseRank(keys, group)
        assert len(keys) == len(first_list(self.word)) < index.base
        assert all(self.lookup.rank(key) == j for j, key in enumerate(keys, 1))
        assert all(block[2] is not None for block in self.blocks)
        index.stats["intervals"] += 1
        index.stats["empty"] += not self.word

    def winner(self):
        """Return the winning turn, -1 for the first token or None for a miss."""
        idx = self.index
        if self.initial in idx.active:
            return -1
        for base, mask, (last, h, c) in self.blocks:
            inside = idx.local[base, mask]
            if inside is not None:
                return inside
            fires = idx.hit[last, h] if c is None else idx.fires(last, c)
            if fires:
                return last
        return None

    def resolve(self, turn, rank):
        answer = 0
        offset = None
        if turn is not None:
            key = 0 if turn == -1 else (turn+1)*self.index.base+rank
            answer = self.lookup.rank(key)
            g = self.index.g
            path = self.start_path
            if turn >= 0:
                assert (turn, False) in path and rank > 0
                right = self.index.right[turn]
                child = descent(g, right, self.index.positions[right][rank-1])
                path = [(i, b) for i, b in path if i > turn]+[(turn, True)]+child
                self.index.stats["spliced hits"] += 1
            pos, _, (x, _) = validate(g, self.root, path)
            assert self.p <= pos < self.q and x in self.index.active
            offset = pos-self.p
        direct = next((j for j, (x, _) in enumerate(self.word) if x in self.index.active), None)
        assert offset == direct
        expected = next((r for r, x in enumerate(first_list(self.word), 1)
                         if x in self.index.active), 0)
        assert answer == expected
        return answer, offset


class Job:
    def __init__(self, left, right):
        assert left.index is right.index and len(left.word) == len(right.word)
        self.sides = (left, right)
        merged = []
        self.flips = [0]
        for i, pair in enumerate(zip(left.word, right.word)):
            for side, (label, _) in enumerate(pair):
                if label is not None and (side, label) not in merged:
                    merged.append((side, label))
                    self.flips.append(parity(left.word[:i]))
        self.embed = [Monotone([0]+[merged.index((side, x))+1 for x in first_list(s.word)])
                      for side, s in enumerate(self.sides)]
        self.whole = parity(left.word)

    def output(self, resolved, bottom):
        ranks = [r for r, _ in resolved]
        hits = [f[r] for r, f in zip(ranks, self.embed) if r]
        result = 1 ^ self.flips[min(hits)] if hits else self.whole ^ bottom
        direct = bottom
        visible = zip(self.sides[0].word, self.sides[1].word)
        active = self.sides[0].index.active
        for (x, flag), (y, _) in reversed(list(visible)):
            direct = 1 if x in active or y in active else flag ^ direct
        assert result == direct
        # Win positions are relative to separate, possibly shifted intervals.
        u = self.sides[0]
        win = min((pos for _, pos in resolved if pos is not None), default=None)
        by_path = (bottom ^ u.total if win is None else
                   1 ^ u.base_odd ^ boundary(u.index.g, u.root, u.p+win))
        assert by_path == result
        return result


def batch(index, jobs, active, bottom):
    index.prepare(active)
    sides = [s for job in jobs for s in job.sides]
    turns = [s.winner() for s in sides]
    # Address zero is a dummy read for misses and first-token hits.
    req = [i+1 if i is not None and i >= 0 else 0 for i in turns]
    sources = [0 if r is None else index.ranks[r] for r in index.right]
    indices = route([0]+sources, req)
    ranks = [s.resolve(i, r) for s, i, r in zip(sides, turns, indices)]
    for j, job in enumerate(jobs):
        job.output(ranks[2*j:2*j+2], bottom ^ (j & 1))
    index.stats["paired evaluations"] += len(jobs)
    index.stats["routed requests"] += len(req)


def stress():
    # All lengths are exact. No huge token sequences are materialized.
    edges, lengths = [None], [1]
    for i in range(130):
        edges.append((i, lengths[i], i))
        lengths.append(2*lengths[i])
    edges.append((130, 2**129+17, 115))
    lengths.append(2**129+17+2**115)
    root = len(edges)-1
    checked = 0
    for p in (0, 3, 2**125+1, 2**129, 2**129+16, 2**129+17):
        for q in (p+1, lengths[root]-1, lengths[root]):
            leaf, turns = pieces(edges, lengths, root, p, q)
            assert leaf == 0
            for (i, _, size), (h, _, _) in zip(turns, turns[1:]):
                assert preceding_lengths(edges, h)[i] == size
            checked += 1
    print("unexpanded 130-bit interval tests", checked)


def exhaustive_geometry():
    # Three terminals (empty, a, b), then three arbitrary legal joins.
    # Repeated children and cuts at either endpoint are allowed.
    edges = [None, None, None]
    strings = ["", "a", "b"]
    lengths = [0, 1, 1]
    totals = Counter()

    def visit():
        n = len(edges)
        if n == 6:
            totals["grammars"] += 1
            for p in range(lengths[-1]+1):
                for q in range(p, lengths[-1]+1):
                    leaf, path = pieces(edges, lengths, n-1, p, q)
                    part = strings[leaf] if leaf is not None else ""
                    for i, _, size in path:
                        part += strings[edges[i][2]][:size]
                    assert part == strings[-1][p:q]
                    for (i, _, size), (h, _, _) in zip(path, path[1:]):
                        assert preceding_lengths(edges, h)[i] == size
                        totals["adjacent turns"] += 1
                    totals["intervals"] += 1
            return
        for i, j in product(range(n), repeat=2):
            for cut in range(lengths[i]+1):
                edges.append((i, cut, j))
                strings.append(strings[i][:cut]+strings[j])
                lengths.append(cut+lengths[j])
                visit()
                edges.pop()
                strings.pop()
                lengths.pop()

    visit()
    print("exhaustive clipped geometry", dict(sorted(totals.items())))


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to retain assertions.")
    rng = Random(120759)
    tries = 0
    for group in (1, 2, 4, 8):
        for n in range(1, 10):
            for keys in combinations(range(9), n):
                lookup = PromiseRank(list(keys), group)
                for r, k in enumerate(keys, 1):
                    assert lookup.rank(k) == r
                    tries += 1
    for n in range(1, 80):
        keys = sorted(set(1 << j for j in range(n)) | {0, 2**130+3})
        tree = PromiseRank(keys, 16)
        assert [tree.rank(k) for k in keys] == list(range(1, len(keys)+1))
    print("exhaustive small promised-key lookups", tries, "wide sparse tries", 79)

    # An inner right child is nonempty but completely clipped away at
    # precisely the outer split. It must not contribute to the interval.
    g = Grammar()
    a, b, c = (g.terminal(j) for j in range(3))
    ab = g.join(a, 1, b)
    root = g.join(ab, 1, c)
    x = Index(g, 2)
    t = Interval(x, root, 0, 2)
    assert len(t.blocks) == 1 and t.blocks[0][2][0] == root
    assert [z for z, _ in t.word] == [0, 2]
    exhaustive_geometry()

    stats = Counter()
    for _ in range(32):
        g = Grammar()
        for j in range(5):
            g.terminal(j, 0)
        g.terminal(None, 1)
        g.terminal(empty=True)
        for i in range(31):
            a, b = rng.choices(range(len(g.word)), k=2)
            g.join(a, rng.randrange(len(g.word[a])+1), b)
        idx = Index(g, 2)
        jobs = []
        for i in range(7, len(g.word)):
            for p in range(len(g.word[i])+1):
                for q in range(p, len(g.word[i])+1):
                    left = Interval(idx, i, p, q)
                    if left.word:
                        j = rng.choice([j for j, w in enumerate(g.word) if len(w) >= q-p])
                        start = rng.randint(0, len(g.word[j])-q+p)
                        right = Interval(idx, j, start, start+q-p)
                    else:
                        right = Interval(idx, i, p, q)
                    jobs.append(Job(left, right))
        for bits in product((0, 1), repeat=5):
            active = {i for i, flag in enumerate(bits) if flag}
            for j in range(0, len(jobs), len(g.word)):
                batch(idx, jobs[j:j+len(g.word)], active, bits[0])
        stats.update(idx.stats)

    # Three disjoint, shifted jobs in shared words, repeated labels,
    # ignored tokens, deep clipping, sparse first occurrences and long edges.
    g = Grammar()
    first = [(None, 1) if i % 3 else (i//3, 0) for i in range(96)]
    second = [(i//3, 0) if i % 3 == 1 else (None, 0) for i in range(96)]
    u = g.build(first*2)
    v = g.build(second*2)
    for i in range(5):
        u = g.join(u, 177-i, u)
        v = g.join(v, 177-i, v)
    idx = Index(g, 4)
    jobs = [Job(Interval(idx, u, start, start+128, 16),
                Interval(idx, v, start+3, start+131, 16))
            for start in (0, 260, 520)]
    for job in jobs:
        assert all(l[0] is None or r[0] is None
                   for l, r in zip(job.sides[0].word, job.sides[1].word))
    for i in range(34):
        active = {i} if i < 32 else set() if i == 32 else set(range(32))
        batch(idx, jobs, active, i & 1)
    stats.update(idx.stats)
    for kind in ("near boundary", "internal", "far", "top", "duplicate label", "empty"):
        assert stats[kind] > 0, kind
    print("interval and batch totals", dict(sorted(stats.items())))
    stress()


if __name__ == "__main__":
    main()
