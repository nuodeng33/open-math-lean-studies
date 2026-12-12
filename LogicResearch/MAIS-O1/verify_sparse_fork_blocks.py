"""Exact arithmetic and recovery checks for SPARSE-FORK-BLOCKS.md."""
from collections import Counter, defaultdict
from random import Random
from verify_right_turn_tables import decomposition, make_table, probe

rng = Random(14589)
stats = Counter()


def check(b, rules, words):
    B, D = b*b, b**3
    n = len(rules)
    width = B+B.bit_length()-1
    root = max(range(n), key=lambda i: len(words[i]))
    w = words[root]
    boundary = {}
    for i, r in enumerate(rules):
        if r:
            left, cut, right = r
            boundary[i] = decomposition(rules, left, cut-1, cut)[0]
    U = [rng.randrange(2) for _ in range(len(w)+20)]
    lifts = [0 if r is None else r[1]+len(U)*rng.randrange(9) for r in rules]
    # The integer O_g is represented by g times a full table length.
    table = {}
    for g in range(n//B):
        table[g], J = make_table(rules, B, g, U, lifts)
    period = J << ((n//B)*width)
    groups = defaultdict(set)
    work, incidents, rows = [], [], []
    for job in range(40):
        p, q = sorted(rng.sample(range(len(w)+1), 2))
        turn, pieces, _ = decomposition(rules, root, p, q)
        d = sum(1 << (i//B*width+i % B) for i in turn)
        rows.append((J*d+sum(lifts)+5, p))
        indices = [k for k, _, _ in pieces]
        prev = dict(zip(indices[1:], indices))
        long_gaps = {k: h for k, h in prev.items() if h-k > B}
        assert len(long_gaps) <= n//B
        for g in {k//D for k in indices}:
            group = [k for k in indices if k//D == g]
            v = h = group[0]
            recovered = [v]
            v = rules[v][0]
            while rules[v] and v//D == g:
                if v in turn:
                    v = rules[v][2]
                    continue
                if h-v <= B:
                    next_hit = v in boundary[h]
                    stats["near locator"] += 1
                else:
                    next_hit = long_gaps.get(v) == h
                    stats["sparse locator hits"] += next_hit
                    stats["sparse locator skips"] += not next_hit
                if next_hit:
                    recovered.append(v)
                    h = v
                v = rules[v][0]
            assert recovered == group
        far = []
        for k, a, z in pieces:
            h = prev.get(k)
            fresh = set(w[a:z])-set(w[p:a])
            if h is None or h//B != k//B or len(fresh) > B:
                stats["exceptional"] += 1
                continue
            kind = h-k > b
            if kind:
                far.append(k)
            groups[kind, k].update(fresh)
            for label in fresh:
                work.append((job, k, kind, label, w[p:q].index(label)+5))
        assert len(far) <= n//b
        incidents.append(far)

    # Build a master inventory of columns for both labels of the gap test.
    cols = []
    lookup = {}
    blocks = {}
    for kind in (False, True):
        for k in range(n):
            labels = sorted(groups[kind, k])
            size = b**(3+int(kind))
            assert len(labels) <= size
            block = []
            for slot in range(size):
                shift = 0
                if slot < len(labels):
                    g, i = divmod(k, B)
                    t = words[rules[k][2]].index(labels[slot])
                    shift = g*period+J*(i << (g*width+B))+rules[k][1]+t
                    lookup[kind, k, labels[slot]] = slot
                block.append(len(cols))
                noise = rng.randint(0, 9)
                cols.append((shift+noise, noise))
            blocks[kind, k] = block

    P0, Q0 = map(sum, zip(*rows))
    P1, Q1 = map(sum, zip(*cols))
    size = period*(n//B)
    C0 = 1+P0+Q0+len(rows)*size
    C1 = len(rows)*C0+1+P1+Q1
    pads = []
    for pos, neg in cols:
        front, back = P1-pos+neg, 1+Q1-neg+pos
        assert front >= 0 and back > 0 and front+back+len(rows)*C0 == C1
        pads.append(front)
    near = [blocks[False, k] for k in range(n)]
    dictionaries = [near]+[[blocks[True, k] for k in forks] for forks in incidents]
    origins = [0]
    for seq in dictionaries:
        origins.append(origins[-1]+C1*sum(len(piece) for piece in seq))
    for row, k, kind, label, target in work:
        seq = row+1 if kind else 0
        part = incidents[row].index(k) if kind else k
        slot = lookup[kind, k, label]
        width1 = b**(3+int(kind))
        hi, lo = divmod(part*width1+slot, b**5)
        assert hi < b**4
        marker = C1*lo
        base = origins[seq]+P0+P1+C0*row+C1*b**5*hi
        index, x = divmod(base+marker-origins[seq], C1)
        fork, leaf = divmod(index, width1)
        col = dictionaries[seq][fork][leaf]
        assert col == blocks[kind, k][slot]
        x -= pads[col]+row*C0+P0-rows[row][0]+rows[row][1]
        g, x = divmod(x, period)
        assert k//B == g
        real, val = probe(table[g], x, U)
        assert real % len(U) == target and val == U[target]
        stats["far reads" if kind else "near reads"] += 1
        stats["noninitial blocks"] += bool(kind and part > 0)
        stats["upper selectors"] += hi > 0


def run():
    for b, n in ((2, 64), (4, 192)):
        for _ in range(12):
            rules = [None]*12
            words = [[j] for j in range(12)]
            for i in range(len(words), n):
                left = max(0, i-rng.choice((1, 1, 1, 2, 3, 5, 6, 7)))
                right = rng.randrange(i) if rng.randrange(4) == 0 else rng.randrange(12)
                cut = len(words[left])
                if rng.randrange(9) == 0:
                    cut = rng.randint(1, cut)
                rules.append((left, cut, right))
                words.append(words[left][:cut]+words[right])
            check(b, rules, words)
    assert all(stats.values())
    print(dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    run()
