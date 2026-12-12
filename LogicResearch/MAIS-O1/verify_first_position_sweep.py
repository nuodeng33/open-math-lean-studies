"""Finite checks for FIRST-POSITION-SWEEP.md. No PA proof generator."""
from random import Random

rng = Random(460131)


def add(rules, words, left, cut, right):
    assert 0 <= cut <= len(words[left])
    rules.append((left, cut, right))
    words.append(words[left][:cut]+words[right])
    return len(rules)-1


def interval(rules, words, root, a, b):
    if a == b:
        return 0
    start, end, saved = 0, b, []
    while rules[root]:
        l, size, r = rules[root]
        split = start+size
        if a >= split:
            root, start = r, split
        else:
            if split < end:
                saved.append((r, end-split))
            root, end = l, min(end, split)
    assert start == a
    for child, cut in reversed(saved):
        part = add(rules, words, child, cut, 0)
        root = add(rules, words, root, len(words[root]), part)
    return root


def contracts(edges, source, lo, hi, out):
    # A record has two successors, each a (target, weight) pair.
    # The first applies up to but excluding the switch slot.
    keep = {source}
    keep.update(i for i, (s, _, _) in edges.items() if lo < s < hi)
    jump, reduced = {-1: (-1, 0)}, {}

    def skip(edge):
        dest, val = edge
        last, extra = jump[dest]
        return last, val+extra

    for node in sorted(edges):
        s, l, r = edges[node]
        if node in keep:
            reduced[node] = (s, skip(l), skip(r))
            jump[node] = (node, 0)
        else:
            jump[node] = skip(l if lo < s else r)
    work = len(edges)+len(keep)
    if hi-lo == 1:
        assert keep == {source}
        s, l, r = reduced[source]
        end, value = l if lo < s else r
        assert end == -1
        out.append(value)
        return work
    mid = (lo+hi)//2
    return (work + contracts(reduced, source, lo, mid, out)
            + contracts(reduced, source, mid, hi, out))


def sweep(rules, words, root):
    first = {}
    for k, label in enumerate(words[root]):
        if label:
            first.setdefault(label, k)
    if not first:
        return []
    n = len(first)
    lasts = {label: j+1 for j, label in enumerate(first)}
    edges = {}
    for idx, rule in enumerate(rules):
        if rule is None:
            edges[idx] = (0, (-1, 0), (-1, 0))
        else:
            l, cut, r = rule
            boundary = max((lasts.get(z, 0) for z in words[l][:cut]), default=0)
            edges[idx] = (boundary, (l, 0), (r, cut))
    source = len(edges)
    edges[source] = (0, (root, 0), (root, 0))
    ans = []
    work = contracts(edges, source, 0, n, ans)
    assert ans == list(first.values())
    assert work <= 8*(len(edges)+n)*(1+n.bit_length())
    return list(zip(first, ans))


def addresses():
    checks = hits = positions = 0
    lists = []
    for _ in range(150):
        rules = [None]*14
        words = [[]]+[[j] for j in range(13)]  # 0 is a blank
        for _ in range(55):
            l = rng.randrange(len(words))
            r = rng.randrange(len(words))
            cut = rng.choice((len(words[l]), rng.randrange(len(words[l])+1)))
            add(rules, words, l, cut, r)
        y = max(range(len(words)), key=lambda k: len(words[k]))
        for _ in range(18):
            a, b = sorted(rng.choices(range(len(words[y])+1), k=2))
            rs, ws = rules[:], words[:]
            head = interval(rs, ws, y, a, len(words[y]))
            assert ws[head] == words[y][a:]
            r = interval(rs, ws, y, a, b)
            assert ws[r] == words[y][a:b]
            full, sub = sweep(rs, ws, head), sweep(rs, ws, r)
            assert sub == [(z, t) for z, t in full if t < b-a]
            positions += len(full)+len(sub)
            mask = rng.randrange(1 << 13) & ~1
            got = next(((z, t) for z, t in full if (mask >> z) & 1), None)
            want = next(((z, t) for t, z in enumerate(ws[r]) if (mask >> z) & 1), None)
            assert (got if got and got[1] < b-a else None) == want
            checks += 1
            hits += want is not None
            if full:
                lists.append([t for z, t in full])
    print("intervals, hits, first positions", checks, hits, positions)
    return lists


def packed_reads(lists):
    tests = negatives = decreasing = 0
    for _ in range(300):
        v = rng.choice(lists)
        h = rng.randint(3, 21)
        # Include columns crossing many bit-length boundaries.
        v = sorted(set(v+[rng.getrandbits(rng.randrange(1, 145)) for _ in range(10)]))
        K = max(t.bit_length() for t in v)+h+1
        length = 1 << (K+4)
        # Offset parts can both dwarf the word length.
        parts = [(t+b, b) for t in v for b in [rng.getrandbits(K+22)]]
        exp = [max(0, t.bit_length()-h) for t in v]
        for trial in range(5):
            live = [i for i in range(len(v)) if rng.randrange(3) == 0]
            if not live:
                continue
            first = live[0]
            # Use the second copy as a block with nonzero base.
            answers = [[] for _ in range(h)]
            for t in range(5):
                rows = [t << k for k in range(K)]
                p0 = sum(rows)
                c0 = 1+K*length+p0
                cols = parts*2
                p1 = sum(a for a, b in cols)
                c1 = K*c0+1+sum(a+b for a, b in cols)
                slots = [i*c1+c0*e for i, e in enumerate(exp)]
                assert slots[0] == c0*exp[0]
                for k in range(len(v)-1):
                    gap = (c1-K*c0-1)+(K+exp[k+1]-exp[k])*c0
                    assert gap >= 0 and gap == slots[k+1]-slots[k]-1
                for i in range(h):
                    probe = p0+p1+len(v)*c1+c0*i+min(slots[k] for k in live)
                    col, offset = divmod(probe, c1)
                    a, b = cols[col]
                    row, inner = divmod(offset-(p1-a+b), c0)
                    z = inner-(p0-rows[row])
                    assert col == len(v)+first and row == i+exp[first]
                    assert 0 <= z < length and z == v[first]+(t << row)
                    answers[i].append(z.bit_count() % 2)
            got = 0
            for i, seq in enumerate(answers):
                pair = next(j for j in range(4) if seq[j] == seq[j+1])
                got |= (1-pair % 2) << i
                tests += 1
            assert got == v[first] >> exp[first]
            negatives += parts[first][1] > length
            # In a sorted list the exponents cannot decrease. The padding
            # identity itself should still work on arbitrary re-orderings.
            for e, f in zip(exp[::-1], exp[-2::-1]):
                assert c1-1+c0*(f-e) == c1-K*c0-1+(K+f-e)*c0 >= 0
                decreasing += f < e
    print("mantissa bits, large negative parts, descending gaps", tests, negatives, decreasing)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    packed_reads(addresses())
