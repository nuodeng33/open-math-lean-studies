"""Finite checks of HASHED-CONTRIBUTOR-PATHS.md. Run with python -B."""

from collections import Counter
from random import Random

from verify_right_turn_tables import decomposition


rng = Random(243187)
stats = Counter()


def table(rs, words, D):
    """Return path bits, and the label masks under the prefix-flag recurrence."""
    boundary, parts = {}, {}
    for h, rule in enumerate(rs):
        if rule is None:
            continue
        u, end, _ = rule
        path = []
        bits = set()
        while u >= h - D and rs[u] is not None:
            l, length, r = rs[u]
            if end <= length:
                u = l
            else:
                bits.add(u)
                end -= length
                path.append((u, end))
                u = r
        labels = label_set(words[u][:end])
        for k, size in reversed(path):
            left, cut, right = rs[k]
            assert labels == label_set(words[right][:size])
            parts[k, h] = labels
            labels |= label_set(words[left][:cut])
            stats["unwound flags"] += 1
        assert labels == label_set(words[rule[0]][:rule[1]])
        boundary[h] = bits
    return boundary, parts


def label_set(word):
    return sum(1 << i for i in {i for i, _ in word if i >= 0})


def hit(word, mask):
    return next((item for item in word if item[0] >= 0 and mask >> item[0] & 1), None)


def accumulate(bits, weights, base, top):
    # Exclusive prefix boundaries, retaining absolute indices for convenience.
    sums = {base: 0}
    for i in range(base, top):
        sums[i + 1] = sums[i] + (weights[i] if i in bits else 0)
    return sums


def jumps(rs, turns, lo, hi, D, endpoints, weights):
    """Find all prospective successors, even on slots the chain never uses."""
    base = lo // D * D
    assert base <= lo <= hi < base + 2 * D
    current = accumulate(turns, weights, base, hi)
    out = {}
    for h in range(lo + 1, hi + 1):
        if rs[h] is None:
            continue
        bits, other = endpoints[h]
        step = 1 << D.bit_length()
        same = 0
        while step:
            start = h - same - step
            if start >= lo:
                passes = current[h] - current[start] == other[h] - other[start]
                assert passes == all((i in turns) == (i in bits)
                                     for i in range(start, h))
                stats["hash tests"] += 1
                if passes:
                    same += step
            step //= 2
        k = h - 1 - same
        if k >= lo and k in bits and k not in turns:
            out[h] = k
    return out


def double(links, parts, hi, successor, top_mask, active, D):
    """Aggregate hit edges in reverse traversal order with a sentinel."""
    infinity = (len(parts) + hi + 2, -1)
    state = {None: (None, infinity)}
    for h, k in links.items():
        state[h] = (k, (k, h) if active & parts[k, h] else infinity)
    for h in links.values():
        state.setdefault(h, (None, infinity))
    state.setdefault(hi, (None, infinity))
    for _ in range(D.bit_length()):
        state = {h: (state[k][0], min(best, state[k][1]))
                 for h, (k, best) in state.items()}
    best = state[hi][1]
    if best == infinity:
        assert active & top_mask
        return hi, successor
    return best


def check(rs, words, D, b, cases):
    n = len(rs)
    boundary, parts = table(rs, words, D)
    weights = [rng.randrange(1 << (5 * (n + 2).bit_length())) for _ in rs]
    endpoints = {h: (bits, accumulate(bits, weights, max(0, h - D), h))
                 for h, bits in boundary.items()}
    sample = set(range(rng.randrange(b), n, b))
    data = []
    for root, p, q in cases:
        if p == q:
            stats["empty"] += 1
            continue
        turns, raw, _ = decomposition(rs, root, p, q)
        order = [k for k, _, _ in reversed(raw)]
        after = dict(zip(order, order[1:]))
        flags = {}
        for k, start, end in raw:
            h = after.get(k)
            actual = label_set(words[root][start:end])
            if h is not None and h - k <= D:
                assert actual == parts[k, h]
                flags[k] = parts[k, h]
            else:
                flags[k] = actual
                if h is not None:
                    stats["far pairs"] += 1
        for i in range(b, len(order) + 1):
            if not sample.intersection(order[i - b:i]):
                sample.add(order[i - 1])
        data.append((root, p, q, turns, order, flags, after, raw))

    for root, p, q, turns, order, flags, after, raw in data:
        word = words[root]
        starts = {k: start for k, start, _ in raw}
        boundaries = [0] + [j for j in range(1, len(order)) if order[j] in sample]
        boundaries.append(len(order))
        blocks = []
        for x, y in zip(boundaries, boundaries[1:]):
            block = order[x:y]
            if not block:
                continue
            lo, hi = block[0], block[-1]
            assert len(block) <= b
            links = None
            if hi - lo + 1 <= D:
                links = jumps(rs, turns, lo, hi, D, endpoints, weights)
                recovered = [hi]
                while recovered[-1] in links:
                    recovered.append(links[recovered[-1]])
                assert recovered == block[::-1]
                stats["short"] += 1
                stats["crossed aligned boundary"] += (hi // D != lo // D)
            else:
                stats["long"] += 1
            if y < len(order):
                h = order[y]
                a, cut, _ = rs[h]
                rev = list(dict.fromkeys(i for i, _ in reversed(words[a][:cut]) if i >= 0))
                labels = label_set(word[p:starts[h]])
                assert labels == sum(1 << z for z in rev[:labels.bit_count()])
            else:
                labels = label_set(word[p:q])
            blocks.append((block, links, labels))
        for mask in range(16):
            exact = hit(word[p:q], mask)
            if exact is None:
                assert label_set(word[p:q]) & mask == 0
                stats["miss"] += 1
                continue
            if hit(word[p:p + 1], mask):
                stats["initial"] += 1
                continue
            block, links, _ = next(block for block in blocks if mask & block[2])
            hi = block[-1]
            if links is None:
                win = next(k for k in block if mask & flags[k])
                pair = win, after.get(win)
            else:
                pair = double(links, parts, hi, after.get(hi), flags[hi], mask, D)
                stats["non-top wins"] += pair[0] != hi
            true_k = next(k for k in order if mask & flags[k])
            assert pair == (true_k, after.get(true_k))
            assert hit(words[rs[pair[0]][2]], mask) == exact
            stats["fork wins"] += 1


def trial(b, D):
    rs = [None] * 9
    words = [[(i % 4, i // 4)] for i in range(8)] + [[(-1, 0)]]
    for v in range(9, 100):
        l = max(0, v - rng.choice([1] * 9 + [2, 3, D, D + 1]))
        r = rng.randrange(v if rng.random() < 0.25 else 9)
        size = len(words[l])
        cut = size if rng.random() < 0.8 else rng.randint(1, size)
        rs.append((l, cut, r))
        words.append(words[l][:cut] + words[r])
    longest = max(range(len(rs)), key=lambda v: len(words[v]))
    cases = []
    for _ in range(70):
        v = rng.choice((longest, rng.randrange(len(rs))))
        p = rng.randrange(len(words[v]) + 1)
        q = rng.randint(p, len(words[v]))
        cases.append((v, p, q))
    check(rs, words, D, b, cases)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for b, D in ((2, 4), (4, 16), (8, 8), (8, 32)):
        for _ in range(40):
            trial(b, D)
    print(dict(stats))
    assert all(stats[key] for key in (
        "crossed aligned boundary", "long", "non-top wins", "far pairs", "hash tests"))
