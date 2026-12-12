"""Exact small-instance replay for CLIPPED-EXIT-ORDER.md."""
from collections import Counter
from random import Random
from bisect import bisect_right
from verify_first_position_sweep import contracts

rng = Random(409220)
stats = Counter()


def path(rs, root, p):
    out = []
    while rs[root] is not None:
        a, cut, b = rs[root]
        out.append((root, int(p >= cut)))
        if p >= cut:
            p -= cut
            root = b
        else:
            root = a
    assert p == 0
    return out+[(root, None)]


def local(rs, words, start, B):
    old = {}
    nodes = []
    runs = []

    def leaf(key, suffix):
        nodes.append((None, suffix))
        runs.append([(key, suffix)])
        return len(nodes)-1

    def join(a, cut, b, weight):
        nodes.append(((a, cut, b), weight))
        runs.append(runs[a][:cut]+[(key, code+weight) for key, code in runs[b]])
        return len(nodes)-1

    def ref(i):
        if i not in old:
            old[i] = leaf((i, len(words[i])), 0)
        return old[i]

    for i in range(start, min(start+B, len(rs))):
        if not rs[i]:
            ref(i)
            continue
        l, cut, r = rs[i]
        a, b = ref(l), ref(r)
        cnt = 0
        rem = cut
        for (v, size), code in runs[a]:
            if size > rem:
                if rem:
                    partial = leaf((v, rem), code)
                    a = join(a, cnt, partial, 0)
                    cnt += 1
                    stats["shortenings"] += 1
                break
            rem -= size
            cnt += 1
        old[i] = join(a, cnt, b, 1 << (i-start))
    result = {}
    for v in range(start, min(start+B, len(rs))):
        contents = runs[old[v]]
        first = {}
        expanded = []
        for key, d in contents:
            first.setdefault(key, d)
            expanded.extend([d]*key[1])
        assert len(expanded) == len(words[v])
        assert all(x[1] < y[1] for x, y in zip(contents, contents[1:]))
        ranks = {key: k+1 for k, key in enumerate(first)}
        edges = {}
        for i, (args, power) in enumerate(nodes):
            if args is None:
                edges[i] = (0, (-1, power), (-1, power))
            else:
                a, cut, b = args
                slot = max((ranks.get(key, 0) for key, _ in runs[a][:cut]), default=0)
                edges[i] = (slot, (a, 0), (b, power))
        source = len(nodes)
        edges[source] = (0, (old[v], 0), (old[v], 0))
        got = []
        contracts(edges, source, 0, len(first), got)
        assert got == list(first.values())
        stats["first_codes"] += len(got)
        stats["repeated_keys"] += len(contents)-len(got)
        for x, y in zip(got, got[1:]):
            mask = (1 << ((x ^ y).bit_length()-1))-1
            assert (mask ^ (x & mask))+(y & mask) == y-x-1
            stats["gaps"] += 1
        result[v] = (list(first), got, expanded)
    return result


def run():
    for _ in range(115):
        B = rng.choice([3, 6, 9, 12])
        rs = [None]*7
        words = [[i] for i in range(7)]
        for i in range(7, 43):
            a = rng.choice((i-1, rng.randrange(i)))
            b = rng.choice((a, rng.randrange(i)))
            if len(words[a])+len(words[b]) > 900:
                b = rng.randrange(7)
            cut = rng.choice((len(words[a]), rng.randint(1, len(words[a]))))
            rs.append((a, cut, b))
            words.append(words[a][:cut]+words[b])
        groups = list(range(0, len(rs), B))
        tables = {g: local(rs, words, g, B) for g in groups}
        base = 1 << B
        H = (B+1)*base
        offsets = {}
        for g in groups:
            f = []
            costs = []
            tag = lambda i: base*(i-g+1) if g <= i < g+B else 0
            for i, rule in enumerate(rs):
                if not rule:
                    f.append(0)
                    costs.append(0)
                    continue
                a, _, b = rule
                f.append((tag(a) if i >= g+B else 0)+f[a])
                c = (tag(b) if i >= g+B else 0)+((1 << (i-g)) if tag(i) else 0)
                costs.append(H+c+f[b]-f[i])
                assert 0 <= costs[-1] <= 3*H
            offsets[g] = ([f[i]+tag(i) for i in range(len(rs))], costs)
        for _ in range(70):
            root = rng.choice([42, rng.randrange(len(rs)), max(range(len(rs)), key=lambda j: len(words[j]))])
            mask = rng.randrange(1, 128)
            want = next((k for k, u in enumerate(words[root]) if mask >> u & 1), None)
            if want is None:
                continue
            t = rng.choice([want, rng.randrange(len(words[root])), len(words[root])-1])
            xp, tp = path(rs, root, want), path(rs, root, t)
            verdict = "equal"
            for g in reversed(groups):
                v = next((i for i, _ in xp if g <= i < g+B), None)
                if v is None:
                    continue
                entry = next(i for i, _ in tp if g <= i < g+B)
                assert entry == v
                keys, starts, expanded = tables[g][v]
                rank = next(j+1 for j, (u, c) in enumerate(keys)
                            if any(mask >> z & 1 for z in words[u][:c]))
                initial, costs = offsets[g]
                addr = initial[root] + sum(costs[i] for i, bit in tp if bit)
                assert addr < (len(rs)+2)*H
                slot, d = divmod(addr % H, base)
                assert slot == v-g+1
                real = sum(1 << (i-g) for i, bit in tp if bit and g <= i < g+B)
                assert d == real and d in expanded
                score = bisect_right(starts, d)
                stats["entries"] += 1
                if d in starts and score == rank:
                    continue
                if d not in starts and score == rank:
                    stats["equal_score_repeat"] += 1
                verdict = "before" if score >= rank else "after"
                break
            assert verdict == ("before" if want < t else "after" if want > t else "equal")
            stats[verdict] += 1
    assert all(stats[k] > 0 for k in ("equal", "before", "after", "equal_score_repeat", "shortenings"))
    print(dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    run()
