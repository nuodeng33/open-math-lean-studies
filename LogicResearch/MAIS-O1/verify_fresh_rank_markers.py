"""Small finite checks of FRESH-RANK-MARKERS.md. Run with python -B."""
from collections import Counter
from random import Random

from verify_right_turn_tables import decomposition


stats = Counter()
rng = Random(47871)


def grammar(n=74, alphabet=15):
    rules = [None] * alphabet
    words = [[i] for i in range(alphabet)]
    for v in range(alphabet, n):
        left = max(0, v - rng.choice((1, 1, 1, 1, 2, 3, 5)))
        right = rng.randrange(alphabet if rng.random() < 0.45 else v)
        cut = len(words[left])
        if rng.random() < 0.25 or cut > 350:
            cut = rng.randint(1, min(cut, 250))
        if len(words[right]) > 350:
            right = rng.randrange(alphabet)
        rules.append((left, cut, right))
        words.append(words[left][:cut] + words[right])
    return rules, words


def bitset(right):
    return sum(1 << i for i in right)


def thresholds(rs, words, A, J, F):
    before = {v: words[rule[0]][:rule[1]] for v, rule in enumerate(rs) if rule}
    last = {v: {lab: i for i, lab in enumerate(x)} for v, x in before.items()}
    endpoint, lists, theta = {}, {}, {}
    for h, prefix in before.items():
        end = len(prefix)
        v, pos = rs[h][0], 0
        endpoint[h] = set()
        while rs[v]:
            left, cut, right = rs[v]
            if pos + cut >= end:
                v = left
                continue
            i = v
            pos += cut
            endpoint[h].add(i)
            v = right
            if h // A != i // A:
                continue
            key = i, h
            order = sorted(set(prefix[pos:]), key=lambda lab: (last[i].get(lab, -1), lab))
            lists[key] = order
            if h - i < J:
                if len(order) < F:
                    theta[key] = None  # always fail
                elif order[F - 1] not in last[i]:
                    theta[key] = -1  # always pass
                else:
                    c = last[i][order[F - 1]]
                    theta[key] = bitset(decomposition(rs, left, c, c + 1)[0])
    return endpoint, lists, theta


def turn_scan(left, endpoint, lo, hi, top=None):
    """Return current h at every contributing i, skipping through top if given."""
    previous = top
    result = {}
    for i in range(hi - 1 if top is None else top - 1, lo - 1, -1):
        if i not in left:
            continue
        if previous is None:
            previous = i
        elif i in endpoint[previous]:
            result[i] = previous
            previous = i
    return result


def low_table(theta, v, u, A, J, bits):
    """Transfer the global tag to the window, then read the extra bits low first."""
    group = {pair: x for pair, x in theta.items()
             if v <= pair[0] < v + A and x is not None and x >= 0}
    table = {pair: x for pair, x in group.items() if u <= pair[0] < u + J}
    mask = (1 << v) - 1
    parts = sorted({x & mask for x in group.values()})
    tag = sum(y < bits & mask for y in parts)
    small = sum((x & mask) in parts[:tag] for x in table.values())

    def unpack(count, below):
        keys = sorted(table, key=lambda k: (table[k] & below, k))
        return set(keys[:count])

    for i in range(v, u):
        old = unpack(small, mask)
        hot = bits >> i & 1
        small = sum((x >> i & 1) < hot or ((x >> i & 1) == hot and pair in old)
                    for pair, x in table.items())
        mask |= 1 << i
        stats["low-rank updates"] += 1
    tiny = unpack(small, mask)
    for pair, x in table.items():
        assert (pair in tiny) == ((x & mask) < (bits & mask))
    return tag, tiny


def local_candidates(left, endpoint, theta, v, u, A, J, bits):
    tag, tiny = low_table(theta, v, u, A, J, bits)
    limit = min(v + A, u + 2*J)
    local = []
    for i in range(u, u + J):
        # A fresh scan of the same extended word for each i.
        h = turn_scan(left, endpoint, i, limit).get(i)
        if h is None or h - i >= J:
            continue
        t = theta[i, h]
        if t is None:
            ok = False
        elif t == -1:
            ok = True
        else:
            stats["thresholds"] += 1
            ok = (i, h) in tiny
            for z in range(i - 1, u - 1, -1):
                if (bits ^ t) >> z & 1:
                    ok = bool(bits >> z & 1)
                    break
            else:
                stats["lower ties"] += 1
            assert ok == ((bits & ((1 << i) - 1)) > t)
        if ok:
            local.append((i, h))
    return tag, local


def table_read(rs, A, J, p, q, k, t, T, left, bits, tag, large, ordinal, r):
    """Follow the true digits in the padded word, including copies and spare fields."""
    K = rng.randint(1, 5)
    alpha = rng.randint(0, 4)
    H = alpha + K*(q - p) + 1
    Hbits = (A*J + 4).bit_length()
    # Entries in decreasing significance. The metadata includes dummy
    # zero bits above the selected group and a carry-free selector.
    symbols = []
    selector = (k % A // J) + A*(ordinal + A*r)
    selector_width = (A**3).bit_length() + 2
    inserts = {}
    for v in reversed(range(0, len(rs), A)):
        symbols.extend((selector >> j & 1 if v == k // A * A else 0, None)
                       for j in reversed(range(selector_width)))
        val = tag if v == k // A * A else 0
        assert 0 <= val < 1 << Hbits
        symbols.extend((val >> j & 1, None) for j in reversed(range(Hbits)))
        if not large:
            symbols.extend((bits >> i & 1, None) for i in range(v, v + A))
            for u in range(v, v + A, J):
                for _ in range(J):
                    for i in reversed(range(u, min(u + 2*J, v + A))):
                        symbols.extend(((bits >> i & 1, None), (int(i in left), None)))
            if v == k // A * A:
                inserts[len(symbols)] = None
        for i in reversed(range(v, v + A)):
            symbols.extend(((bits >> i & 1, i), (int(i in left), None)))
            if large and v == k // A * A:
                inserts[len(symbols)] = i

    w = {i: K*rule[1] + rng.randrange(4)*H for i, rule in enumerate(rs) if rule}
    actual = K*(rs[k][1] + t) + rng.randrange(4)*H
    # Use one extra dummy offset per slot in a large-gap group.
    reserve = {i: H*rng.randint(1, 3) for i in range(k//A*A, (k//A+1)*A)}
    reserve[k] += actual
    E = sum(reserve.values())
    S = E + sum(w.values())
    leaf = H*(1 + S)
    stride = leaf + S
    remain = S
    start = 0
    digits = 0
    count = 0
    def spend(i):
        if i is None:
            return E, actual
        return reserve[i], actual if i == k else 0

    path = []
    for length, (bit, i) in enumerate(reversed(symbols)):
        idx = len(symbols) - length
        if idx in inserts:
            size, shift = spend(inserts[idx])
            path.append((size - shift, (stride << length) - remain))
            remain -= size
            start += size - shift
            count += shift > 0
        weight = w.get(i, 0)
        use = weight if i is not None and i > k else 0
        displacement = weight + bit*((stride << length) - use)
        path.append((displacement, (stride << length) - remain))
        start += displacement
        digits += bit << length
        remain -= weight
    assert count == 1 and remain == 0
    address = digits*stride + S + alpha - K*p
    local = address
    for offset, child_length in reversed(path):
        local -= offset
        assert 0 <= local < child_length
    assert local == address - start
    assert 0 <= local < leaf and local % H == alpha + K*T
    stats["padded reads"] += 1


def trial(A, J, F, s):
    rs, words = grammar()
    endpoint, lists, theta = thresholds(rs, words, A, J, F)
    roots = sorted(range(len(rs)), key=lambda i: len(words[i]))[-20:]
    for _ in range(60):
        v = rng.choice(roots)
        word = words[v]
        p = rng.randrange(len(word))
        q = rng.randint(p + 1, len(word))
        right, pieces, visits = decomposition(rs, v, p, q)
        left = set(visits) - right
        bits = bitset(right)
        starts = {i: start for i, start, _ in pieces}
        true = {}
        fresh = {}
        for (h, _, _), (k, start, end) in zip(pieces, pieces[1:]):
            if h // A != k // A:
                continue
            true[k] = h
            fresh[k] = set(word[start:end]) - set(word[p:start])
            order = lists[k, h]
            assert set(order[:len(fresh[k])]) == fresh[k]

        for u in sorted({i // J*J for i in true}):
            group = u // A*A
            top = max(i for i in starts if i // A*A == group)
            big = turn_scan(left, endpoint, group, group + A, top)
            far = [(i, h) for i, h in big.items() if u <= i < u + J and h - i >= J]
            assert len(far) <= 1
            tag, local = local_candidates(left, endpoint, theta, group, u, A, J, bits)
            valid = sorted((i, h) for i, h in true.items()
                           if u <= i < u + J and h - i < J and len(fresh[i]) >= F)
            assert local[:len(valid)] == valid
            stats["extra local candidates"] += len(local) - len(valid)
            stats["crowded windows"] += len(valid) > s
            for k in true:
                if not u <= k < u + J or not F < len(fresh[k]) <= A:
                    continue
                h = true[k]
                r = rng.randrange(F, len(fresh[k]))
                lab = lists[k, h][r]
                t = words[rs[k][2]].index(lab)
                T = word.index(lab, p, q) - p
                assert starts[k] + t == p + T
                large = h - k >= J
                if large:
                    assert far == [(k, h)]
                    static = top % A
                    ordinal = 0
                    stats["large-gap wins"] += 1
                elif len(valid) > s:
                    stats["crowded wins"] += 1
                    continue
                else:
                    static = tag
                    ordinal = sum(i < k for i, _ in local)
                    assert ordinal < s and local[ordinal] == (k, h)
                    stats["thin wins"] += 1
                    stats["nonzero ordinals"] += ordinal > 0
                    stats["nonzero tags"] += tag > 0
                # Sample reads, since one explicit integer bit is allocated per duplicate.
                if rng.randrange(4) == 0:
                    table_read(rs, A, J, p, q, k, t, T, left, bits,
                               static, large, ordinal, r)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for args in ((8, 2, 1, 1), (8, 4, 1, 2), (16, 4, 2, 2), (16, 8, 1, 2)):
        for _ in range(50):
            trial(*args)
    print(dict(stats))
    assert all(stats[k] > 0 for k in ("padded reads", "large-gap wins", "thin wins",
                                      "nonzero ordinals", "nonzero tags",
                                      "extra local candidates", "crowded wins", "lower ties"))
