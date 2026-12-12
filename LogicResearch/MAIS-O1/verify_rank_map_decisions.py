"""Finite replay of RANK-MAP-DECISIONS.md. Python 3, assertions enabled.

The tests use small blocking parameters so exceptional cases are exercised.
They check functions and circuits' defining recurrences, not PA proof files.
"""
from itertools import combinations_with_replacement, product
from random import Random


class PackedTable:
    """Column patterns over short groups of input addresses."""
    def __init__(self, values, h):
        assert h > 0 and not (h & (h-1))
        self.h = h
        self.columns = []
        for start in range(0, len(values), h):
            block = values[start:start+h]
            self.columns.append([
                sum(((v >> j) & 1) << k for k, v in enumerate(block))
                for j in range(max(values).bit_length())
            ])

    def __getitem__(self, i):
        higher, lower = divmod(i, self.h)
        # Only one high selector fires. Its patterns select low-address bits.
        return sum(((mask >> lower) & 1) << j
                   for j, mask in enumerate(self.columns[higher]))


class Monotone:
    def __init__(self, data, h=2):
        assert all(x <= y for x, y in zip(data, data[1:]))
        self.h = h
        base, tag, small, large = [], [], [], []
        for start in range(0, len(data), h):
            part = data[start:start+h]
            base.append(part[0])
            if part[-1] - part[0] > h*h:
                tag.append(1 + len(large)//h)
                large.extend(part)
                small.extend([0]*len(part))
            else:
                tag.append(0)
                small.extend(x-part[0] for x in part)
        self.base, self.tag, self.small, self.large = (
            PackedTable(values, h) for values in (base, tag, small, large))
        self.exceptions = len(large) > 0

    def __getitem__(self, i):
        g, offset = divmod(i, self.h)
        pointer = self.tag[g]
        if pointer:
            return self.large[(pointer-1)*self.h + offset]
        return self.base[g] + self.small[i]


def tile_groups(weights, flags, b):
    """Recover each group sum from tile digits and a small carry."""
    assert len(flags) == len(weights)
    cols = max(1, (max(weights).bit_length()+b-1)//b)
    radix = 1 << b
    for g in range(0, len(flags), b):
        values = weights[g:g+b]
        bits = flags[g:g+b]
        carry = result = 0
        for s in range(cols):
            tile = [(a >> (b*s)) & (radix-1) for a in values]
            t = sum(x*bit for x, bit in zip(tile, bits))
            assert 0 <= t < b*radix
            carry, digit = divmod(carry+t, radix)
            assert 0 <= carry < b
            result += digit << (s*b)
        result += carry << (b*cols)
        assert result == sum(x*bit for x, bit in zip(values, bits))
        yield result


def check_turns(weights, turns, b):
    """Return validity and raw position for a structural root-to-leaf path.

    A turn is -1 for left, +1 for right and zero off the path.
    Indices increase from descendants to ancestors.
    """
    left = [t == -1 for t in turns]
    right = [t == 1 for t in turns]
    before = 0
    direct = True
    for i, l in enumerate(weights):
        if left[i] and not before < l:
            direct = False
        before += l*right[i]

    within, picks, tested = [], [], []
    for start in range(0, len(weights), b):
        stop = min(start+b, len(weights))
        # This selector depends only on the local flags and fixed constants.
        eligible = [i for i in range(start, stop) if left[i]]
        def slack(i):
            return weights[i] - sum(right[k]*weights[k] for k in range(start, i))
        best = min(eligible, key=slack, default=start)
        tested.append(left[best])
        within.extend(right[i] and i < best for i in range(start, stop))
        picks.extend(i == best for i in range(start, stop))

    prefix = 0
    weak = True
    for take, total, part, chosen in zip(tested,
            tile_groups(weights, right, b), tile_groups(weights, within, b),
            tile_groups(weights, picks, b)):
        if take and not prefix+part < chosen:
            weak = False
        prefix += total
    assert (weak, prefix) == (direct, before)
    return weak, prefix


def first_list(word):
    return list(dict.fromkeys(x for x, _ in word if x is not None))


def parity(word):
    return sum(f for _, f in word) % 2


class Grammar:
    def __init__(self):
        self.word, self.edges, self.ord, self.pref_parity = [], [], [], []

    def terminal(self, event=None, flip=0, empty=False):
        k = len(self.word)
        self.word.append([] if empty else [(event, flip)])
        self.edges.append(None)
        self.ord.append(None)
        self.pref_parity.append(0)
        return k

    def join(self, a, cut, b):
        k = len(self.word)
        assert 0 <= cut <= len(self.word[a])
        front = self.word[a][:cut]
        visible = first_list(front)
        assert visible == first_list(self.word[a])[:len(visible)]
        right = first_list(self.word[b])
        transfers = [len(visible)+len(set(right[:i])-set(visible))
                     for i in range(len(right)+1)]
        self.word.append(front+self.word[b])
        self.edges.append((a, cut, b))
        self.ord.append((len(visible), Monotone(transfers)))
        self.pref_parity.append(parity(front))
        return k

    def build(self, word):
        if not word:
            return self.terminal(empty=True)
        if len(word) == 1:
            return self.terminal(*word[0])
        k = len(word)//2
        return self.join(self.build(word[:k]), k, self.build(word[k:]))

    def paths(self, root, flags=(), odd=0):
        if self.edges[root] is None:
            if self.word[root]:
                yield root, flags, odd
            return
        a, _, b = self.edges[root]
        yield from self.paths(a, flags+((root, -1),), odd)
        yield from self.paths(b, flags+((root, 1),), odd ^ self.pref_parity[root])

    def verify_paths(self, root, block):
        costs = [edge[1] if edge else 0 for edge in self.edges]
        seen, dropped = {}, 0
        for token, flags, odd in self.paths(root):
            path = [0]*len(costs)
            for i, direction in flags:
                path[i] = direction
            valid, pos = check_turns(costs, path, block)
            if not valid:
                dropped += 1
                continue
            assert pos not in seen
            seen[pos] = self.word[token][0]
            assert odd == parity(self.word[root][:pos])
        assert len(seen) == len(self.word[root])
        assert [seen[i] for i in range(len(seen))] == self.word[root]
        return dropped

    def evaluate(self, active):
        ranks, positions = [], []
        for i, edge in enumerate(self.edges):
            if edge is None:
                r = int(bool(self.word[i]) and self.word[i][0][0] in active)
                pos = 0 if r else None
            else:
                a, cut, b = edge
                c, transfer = self.ord[i]
                first = 0 < ranks[a] <= c
                assert first == (positions[a] is not None and positions[a] < cut)
                if first:
                    r, pos = ranks[a], positions[a]
                elif ranks[b]:
                    r, pos = transfer[ranks[b]], cut+positions[b]
                else:
                    r, pos = 0, None
            ranks.append(r)
            positions.append(pos)
            labels = first_list(self.word[i])
            assert r == next((k for k, x in enumerate(labels, 1) if x in active), 0)
            assert pos == next((k for k, (x, _) in enumerate(self.word[i]) if x in active), None)
        return ranks


class Pair:
    def __init__(self, g, u, v):
        self.u, self.v = u, v
        left, right = g.word[u], g.word[v]
        assert len(left) == len(right)
        timeline, self.odd = [], [0]
        for i, pair in enumerate(zip(left, right)):
            for side, (label, _) in enumerate(pair):
                if label is not None and (side, label) not in timeline:
                    timeline.append((side, label))
                    self.odd.append(parity(left[:i]))
        self.total = parity(left)
        self.transfer = [Monotone([0]+[1+timeline.index((side, x)) for x in first_list(w)])
                         for side, w in enumerate((left, right))]

    def output(self, g, active, bottom, ranks):
        hits = [f[ranks[j]] for f, j in zip(self.transfer, (self.u, self.v)) if ranks[j]]
        bit = 1 ^ self.odd[min(hits)] if hits else bottom ^ self.total
        direct = bottom
        for (l, p), (r, _) in reversed(list(zip(g.word[self.u], g.word[self.v]))):
            direct = 1 if l in active or r in active else direct ^ p
        assert bit == direct
        return bit


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to retain the verification assertions.")
    rng = Random(120758)
    tested = exceptions = 0
    for n in range(1, 7):
        for data in combinations_with_replacement(range(9), n):
            f = Monotone(data)
            assert [f[j] for j in range(n)] == list(data)
            tested += 1
            exceptions += f.exceptions
    assert exceptions
    print("monotone maps", tested, "with exceptional groups", exceptions)

    vectors = 0
    for block in (1, 2, 4, 8):
        for _ in range(8):
            costs = [rng.getrandbits(13) for _ in range(6)]
            for flags in product((-1, 0, 1), repeat=6):
                check_turns(costs, flags, block)
                vectors += 1
    print("turn and tile checks", vectors)

    # A path clipped out of the left child can collide numerically with
    # a valid right path. A mere range test on the total position fails.
    g = Grammar()
    a, b, c = (g.terminal(j) for j in range(3))
    ab = g.join(a, 1, b)
    root = g.join(ab, 1, c)
    assert g.verify_paths(root, 2) == 1

    pairs = paths = rejected = 0
    for _ in range(70):
        g = Grammar()
        for x in (None, *range(6)):
            for flip in (0, 1):
                g.terminal(x, flip)
        g.terminal(empty=True)
        for _ in range(30):
            a, b = rng.choices(range(len(g.word)), k=2)
            g.join(a, rng.randrange(len(g.word[a])+1), b)
        by_length = {}
        for i, w in enumerate(g.word):
            by_length.setdefault(len(w), []).append(i)
            if i >= 15:
                paths += len(w)
                rejected += g.verify_paths(i, 4)
        jobs = [Pair(g, i, rng.choice(by_length[len(g.word[i])])) for i in range(15, 45)]
        for bits in product((0, 1), repeat=6):
            active = {i for i, bit in enumerate(bits) if bit}
            ranks = g.evaluate(active)
            for j, job in enumerate(jobs):
                job.output(g, active, bits[j % 6], ranks)
                pairs += 1
    print("paired evaluations", pairs, "legal paths", paths, "clipped paths", rejected)

    # Long repeated streams, isolated first hits after repeated blocks and
    # a genuine negation/left/right schedule with disjoint event slots.
    g = Grammar()
    u = g.build([(None, 1), (0, 0), (None, 1), (2, 0)])
    v = g.build([(None, 0), (None, 0), (1, 0), (None, 0)])
    for _ in range(6):
        u, v = (g.join(i, len(g.word[i]), i) for i in (u, v))
    u = g.join(u, 249, g.terminal(3))
    v = g.join(v, 249, g.terminal())
    assert g.verify_paths(u, 4) == g.verify_paths(v, 4) == 7
    long_pair = Pair(g, u, v)
    for bits in product((0, 1), repeat=5):
        active = {i for i, bit in enumerate(bits[:4]) if bit}
        long_pair.output(g, active, bits[-1], g.evaluate(active))
    print("long disjoint schedules", 32, "positions per stream", len(g.word[u]))

    # Some left children contain the current or a future label behind a
    # cut. Resolve the equations using the visible dependencies alone.
    g = Grammar()
    jobs = []
    for k in range(5):
        other = [(k, 1), (k+1, 0), (0, 1)]
        visible = g.build(other)
        padded = g.join(visible, 3, g.terminal(7))
        u = g.join(padded, 3, g.terminal(empty=True))
        v = g.build([(None, 0), (1, 0), (k+1, 0)])
        jobs.append(Pair(g, u, v))
    consistent = {}
    for bits in product((0, 1), repeat=8):
        active = {i for i, bit in enumerate(bits) if bit}
        ranks = g.evaluate(active)
        if all(job.output(g, active, bits[0], ranks) == bits[i+3]
               for i, job in enumerate(jobs)):
            assert bits[:3] not in consistent
            consistent[bits[:3]] = bits[3:]
    assert len(consistent) == 8
    print("nested equations: guesses", 256, "consistent", len(consistent))

    big = [0] + [1 << j for j in range(130)]
    ok, n = check_turns(big, [0]+[1]*130, 8)
    assert ok and n == 2**130-1
    print("unexpanded path position", n)


if __name__ == "__main__":
    main()
