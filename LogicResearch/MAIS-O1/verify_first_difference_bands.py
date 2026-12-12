"""Finite tests for FIRST-DIFFERENCE-BANDS.md.

Small bands exercise repeated decisions, skips and roundoff. The oracle
uses the full words when creating the external advice. The replay of
that advice uses only the splits, flags and exact masked left sums.
"""
from collections import Counter, defaultdict
from itertools import product
from math import gcd
from random import Random


class Grammar:
    def __init__(self):
        self.children = [None, None]
        self.word = [b"0", b"1"]
        self.pairs = {}

    def join(self, i, j):
        if (i, j) not in self.pairs:
            self.pairs[i, j] = len(self.word)
            self.children.append((i, j))
            self.word.append(self.word[i]+self.word[j])
        return self.pairs[i, j]

    def parse(self, word, rng):
        if len(word) == 1:
            return int(word)
        k = rng.randrange(1, len(word))
        return self.join(self.parse(word[:k], rng), self.parse(word[k:], rng))

    def left(self, i):
        return len(self.word[self.children[i][0]])

    def position(self, mask):
        return sum(self.left(i) for i in mask)


def discrepancy(x, y):
    return next(i for i, (a, b) in enumerate(zip(x, y)) if a != b)


def formulas(x, split, y, starts, stats):
    """x is in ordinary zero-based indices. The table uses split coordinates."""
    q = {a: discrepancy(x[split+a:], y) for a in starts}
    starts = sorted(q)
    Q = 1 << (min(q.values()).bit_length()-1)
    assert max(q.values()) < 2*Q and 4*(starts[-1]-starts[0]) <= Q
    if len(starts) == 1:
        return {starts[0]: (False, q[starts[0]])}
    stats["shared families"] += 1
    a0 = starts[0]
    g = gcd(*(a-a0 for a in starts))
    assert all(y[i] == y[i % g] for i in range(Q))
    ex = next((j-split for j in range(split+a0, len(x))
               if x[j] != y[(j-split-a0) % g]), len(x)-split)
    ey = next((j for j in range(len(y)) if y[j] != y[j % g]), len(y))
    result = {}
    exceptions = 0
    for a in starts:
        if ex-a == ey:
            exceptions += 1
            result[a] = (False, q[a])
            stats["exception"] += 1
        elif ex-a < ey:
            result[a] = (True, ex)
            stats["split base"] += 1
        else:
            result[a] = (False, ey)
            stats["later base"] += 1
        use_split, value = result[a]
        assert value-(a if use_split else 0) == q[a]
    assert exceptions <= 1
    return result


def instructions(g, roots, width, heavy, groups, stats):
    d = discrepancy(*[g.word[i] for i in roots])
    state = list(roots)
    origin = [0, 0]
    last = (len(g.word[roots[0]]).bit_length()-1)//width
    result = []
    for band in reversed(range(last+1)):
        S = 1 << (band*width)
        t = max(origin)
        q = d-t
        assert 0 <= q < S << width
        c = q//S
        event = None
        if q >= S and band not in heavy:
            i = int(origin[1] < origin[0])
            X, base = state[i], origin[i]
            while True:
                assert S <= len(g.word[X]) < S << width
                B = base+g.left(X)
                if B <= d and B > t:
                    break
                if B <= d:
                    base = B
                    X = g.children[X][1]
                else:
                    X = g.children[X][0]
            Y = state[1-i]
            Q = 1 << (q.bit_length()-1)
            key = (X, Y, Q, (4*(B-t))//Q)
            groups[key].append(t-B)
            event = (key, i, t-B)
        lines = []
        for side in range(2):
            node = state[side]
            if len(g.word[node]) < S:
                lines.append(None)
                stats["skipped"] += 1
                continue
            while True:
                assert origin[side] <= d < origin[side]+len(g.word[node])
                slot, start = node, origin[side]
                if g.children[node] is None:
                    turn = None
                    break
                boundary = start+g.left(node)
                turn = int(boundary <= d)
                if turn:
                    origin[side] = boundary
                node = g.children[node][turn]
                if len(g.word[node]) < S:
                    break
            state[side] = node
            # Probe coordinates in eighths of a letter.
            h = next(h for h in range(-2, 7)
                     if 8*start+S <= 8*t+8*c*S+2*h*S
                     <= 8*(start+len(g.word[slot]))-S)
            lines.append((slot, turn, h))
        result.append((band, c, lines, event))
    assert origin == [d, d]
    return d, result


def execute(g, roots, width, batch, records, stop, stats):
    state = list(roots)
    masks = [set(), set()]
    previous = None
    p = (len(g.word)+1).bit_length()+7
    for band, c, lines, event in records:
        group = band//batch
        if previous != group:
            previous = group
            low = width*group*batch
            origin = [g.position(mask) for mask in masks]
            current = [((v-origin[1]) << p) >> low for v in origin]
            stats["restarts"] += 1
        S = 1 << (p+band*width-low)
        t = max(current)
        selected = event is not None and event[0] in stop

        for side in range(2):
            if selected:
                (X, _, Q, _), earlier, choice = event
                if side != earlier:
                    continue
                last, exit_turn = X, 1
                probe = current[1-earlier]+((Q << p) >> (low+1))
            elif lines[side] is not None:
                last, exit_turn, h = lines[side]
                probe = t+c*S+(h*S)//4
            else:
                continue
            while True:
                index = state[side]
                if index == last and exit_turn is None:
                    assert g.children[index] is None
                    break
                amount = (g.left(index) << p) >> low
                if amount << low != g.left(index) << p:
                    stats["rounded lengths"] += 1
                if index == last:
                    right = exit_turn
                else:
                    right = int(probe >= current[side]+amount)
                    assert abs(probe-current[side]-amount) >= S//16
                if right:
                    current[side] += amount
                    masks[side].add(index)
                state[side] = g.children[index][right]
                if index == last:
                    break
        if selected:
            # The bit and selected constant are fixed advice for this job.
            use_split, value = choice
            stats["early stops"] += 1
            return g.position(masks[earlier if use_split else 1-earlier])+value
    stats["full paths"] += 1
    assert g.position(masks[0]) == g.position(masks[1])
    return g.position(masks[0])


def batch_test(g, requests, width, batch, heavy, rng, stats):
    groups = defaultdict(list)
    cases = [instructions(g, roots, width, heavy, groups, stats) for roots in requests]
    maps = {}
    for key, shifts in groups.items():
        X, Y, _, _ = key
        maps[key] = formulas(g.word[X], g.left(X), g.word[Y], shifts, stats)
    sampled = {k for k in groups if rng.randrange(4) == 0}
    for (d, data), roots in zip(cases, requests, strict=True):
        # Compile each possible stopping instruction before circuit simulation.
        records = []
        for band, c, lines, event in data:
            if event is not None:
                key, earlier, shift = event
                event = (key, earlier, maps[key][shift])
            records.append((band, c, lines, event))
        # Also force every possible terminal choice and no stop.
        choices = [set(), sampled]
        choices.extend({event[0]} for _, _, _, event in records if event is not None)
        for stop in choices:
            answer = execute(g, roots, width, batch, records, stop, stats)
            assert answer == d
            stats["comparisons"] += 1


def main():
    rng = Random(80394)
    stats = Counter()
    # A periodic prefix followed by two simultaneous deviations exercises
    # the otherwise exceptional equality of the two deviation distances.
    for Q in (16, 32, 64):
        split = Q
        starts = [-Q//2+j for j in range(0, Q//4, 2)]
        Y = b"01"*(3*Q//4)+b"111111"
        for a in starts:
            end = split+a+3*Q//2
            X = b"01"*(end//2)+b"100000"
            formulas(X, split, Y, starts, stats)
    # Multiple actual root pairs enter one shared comparison group.
    g = Grammar()
    pad = 0
    for _ in range(10):
        pad = g.join(pad, pad)
    x = g.join(g.parse(X[:split], rng), g.parse(X[split:], rng))
    y = g.parse(Y, rng)
    pairs = []
    for a in starts:
        prefix = g.parse(X[:split+a], rng)
        lhs = g.join(g.join(pad, x), g.parse(b"0"*(512-len(X)), rng))
        rhs = g.join(g.join(g.join(pad, prefix), y),
                     g.parse(b"0"*(512-split-a-len(Y)), rng))
        pairs.extend(((lhs, rhs), (rhs, lhs)))
    batch_test(g, pairs, 5, 1, set(), rng, stats)
    assert stats["shared families"] > 14
    for width in (1, 2, 3, 6):
        g = Grammar()
        pairs = []
        for n in range(1, 7):
            words = [bytes(a) for a in product(b"01", repeat=n)]
            nodes = [g.parse(word, rng) for word in words]
            pairs.extend((x, y) for x in nodes for y in nodes if x != y)
        for _ in range(120):
            n = rng.randrange(7, 180)
            i = rng.randrange(n)
            x = bytes(rng.choice(b"01") for _ in range(n))
            y = x[:i]+bytes([x[i] ^ 1])+x[i+1:]
            pairs.append((g.parse(x, rng), g.parse(y, rng)))
        batch_test(g, pairs, width, 2, set(), rng, stats)
        batch_test(g, pairs[::11], width, 3, {0, 2}, rng, stats)

    # Odd split lengths above the precision grid force genuine rounding.
    g = Grammar()
    x, y = 0, 1
    for i in range(20):
        x, y = g.join(x, y), g.join(y, x)
    left = g.join(1, x)
    top = g.join(left, 0)
    other = g.join(1, g.join(x, 1))
    batch_test(g, [(top, other), (other, top)], 2, 2, set(), rng, stats)
    assert all(stats[k] for k in ("rounded lengths", "skipped", "early stops",
                                  "full paths", "exception", "later base", "split base"))
    print(dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    main()
