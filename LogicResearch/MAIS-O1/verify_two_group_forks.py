"""TWO-GROUP-FORKS.md. Check the slot order and the two resolutions."""
from collections import Counter
from random import Random
from verify_right_turn_tables import decomposition, recover, make_table, probe

rng = Random(899402)
stats = Counter()


def recover_large(d, g, D, B, groups, size):
    # Row base d in a Thue-Morse word of length 2^(size+4).
    # One static column for each slot and group in that order.
    exps = [((v*D+u)//B)*(B+B.bit_length()-1)+(v*D+u) % B
            for u in range(D) for v in range(groups)]
    H = 1 << (size+4)
    assert all(e < size for e in exps)
    packed = []
    for t in range(5):
        shifts = [t << e for e in exps]
        prefix = sum(shifts)
        stride = H+prefix+1
        marker = stride*g
        row = []
        for u in range(D):
            addr = prefix+stride*groups*u+marker
            column = addr//stride
            pos = d+addr % stride-(prefix-shifts[column])
            assert column == u*groups+g
            assert 0 <= pos < H
            row.append(pos.bit_count() % 2)
        packed.append(row)
    turns = set()
    for u, values in enumerate(zip(*packed)):
        equal = next(i for i in range(4) if values[i] == values[i+1])
        i = g*D+u
        if not (equal & 1):
            turns.add(i)
        assert (i in turns) == bool((d >> exps[u*groups+g]) & 1)
        stats["digits"] += 1
    return turns


def test(b):
    B, D = b*b, b**3
    n = 4*D
    width = B+B.bit_length()-1
    for _ in range(14):
        words = [[i] for i in range(7)]
        rules = [None]*len(words)
        boundaries = {}
        for i in range(len(words), n):
            left = i-1 if rng.randrange(10) else rng.randrange(i)
            right = rng.randrange(7) if rng.randrange(3) else rng.randrange(i)
            size = len(words[left])
            cut = size if rng.randrange(4) else rng.randint(1, size)
            if cut+len(words[right]) > 12000:
                right = rng.randrange(7)
            rules.append((left, cut, right))
            words.append(words[left][:cut]+words[right])
            boundaries[i] = decomposition(rules, left, cut-1, cut)[0]
        root = max(range(n), key=lambda i: len(words[i]))
        w = words[root]
        table = [rng.randrange(2) for _ in range(len(w)+8)]
        lifts = [0 if not entry else entry[1]+len(table)*rng.randrange(4)
                 for entry in rules]
        tables = {}
        for _ in range(30):
            p, q = sorted(rng.sample(range(len(w)+1), 2))
            turn, pieces, _ = decomposition(rules, root, p, q)
            d = sum(1 << ((k//B)*width+k % B) for k in turn)
            # Activate the latest new label to force deeper group selection.
            labels = [v for v in set(w[p:q]) if v != w[p]]
            if not labels:
                continue
            active = max(labels, key=lambda i: w[p:q].index(i))
            g = min(k//D for k, a, z in pieces if active in w[a:z])
            bits = recover_large(d, g, D, B, n//D, n//B*width)
            assert bits == {i for i in turn if i//D == g}
            here = [k for k, a, z in pieces if k//D == g]
            recovered = recover(rules, bits, here[0], g, D, boundaries)
            assert recovered == here
            ranges = {k: (a, z) for k, a, z in pieces}
            k = next(i for i in reversed(recovered)
                     if active in w[slice(*ranges[i])])
            small, slot = divmod(k, B)
            top = max(i for i in here if i//B == small)
            if k == top:
                stats["small tops"] += 1
                stats["inner small tops"] += (top != here[0])
            else:
                parent = here[here.index(k)-1]
                assert parent//B == small
                stats["within small group"] += 1

            t = words[rules[k][2]].index(active)
            if small not in tables:
                tables[small] = make_table(rules, B, small, table, lifts)
            tree, J = tables[small]
            new = d+(slot << (small*width+B))
            index = J*new+sum(lifts)+4-p+rules[k][1]+t
            pos, value = probe(tree, index, table)
            expect = 4+w[p:q].index(active)
            assert pos % len(table) == expect and value == table[expect]
            stats["addresses"] += 1
            stats["earlier cuts"] += any(i > k for i in turn)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    test(2)
    test(4)
    assert stats["inner small tops"] and all(stats.values())
    print(dict(stats))
