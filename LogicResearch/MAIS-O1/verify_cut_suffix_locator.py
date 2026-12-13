"""Finite replay for CUT-SUFFIX-LOCATOR.md. Use Python -B."""
from collections import Counter
from random import Random

from verify_right_turn_tables import decomposition

rng = Random(8572)
stats = Counter()


def trial(b, count):
    D = b*b
    rs = [None]*8
    words = [[i] for i in range(8)]
    boundary, suffix = {}, {}
    for i in range(8, count):
        l = max(0, i-rng.choice((1, 1, 1, 1, 2, b+1, D+1)))
        r = rng.randrange(i if rng.random() < .15 else 8)
        left = words[l]
        cut = len(left) if rng.random() < .92 else rng.randint(1, len(left))
        rs.append((l, cut, r))
        words.append(left[:cut]+words[r])
        boundary[i] = decomposition(rs, l, cut-1, cut)[0]
        suffix[i] = list(dict.fromkeys(reversed(left[:cut])))
    root = max(range(count), key=lambda i: len(words[i]))
    w = words[root]
    # Random grid phase for the pivot test. Fill any missed windows
    # explicitly on these tiny instances. The size lemma is analytic.
    chosen = set(range(rng.randrange(b), count, b))
    cases = []
    for _ in range(35):
        p, q = sorted(rng.sample(range(len(w)+1), 2))
        turns, seq, _ = decomposition(rs, root, p, q)
        idx = [i for i, _, _ in seq[::-1]]
        cases.append((p, q, turns, seq, idx))
        for j in range(b, len(idx)+1):
            if not chosen.intersection(idx[j-b:j]):
                chosen.add(idx[j-1])
    shared = {}
    for p, q, turns, seq, idx in cases:
        pos = {i: a for i, a, _ in seq}
        size = {i: z-a for i, a, z in seq}
        after = dict(zip(idx, idx[1:]))
        far = {i: h for i, h in after.items() if h-i > b}
        for i, h in after.items():
            if h-i <= D:
                assert shared.setdefault((i, h), size[i]) == size[i]
            else:
                stats['job-specific gaps'] += 1

        cuts = [0]+[j for j, i in enumerate(idx) if j and i in chosen]+[len(idx)]
        for lab in set(w[p:q])-{w[p]}:
            active = {lab}
            def hits(items):
                return bool(active.intersection(items))
            def flag(j):
                if j == len(idx):
                    return hits(w[p:q])
                i = idx[j]
                labels = set(w[p:pos[i]])
                assert labels == set(suffix[i][:len(labels)])
                stats['suffix flags'] += 1
                return hits(suffix[i][:len(labels)])
            x, y = next((x, y) for x, y in zip(cuts, cuts[1:]) if flag(y))
            group = idx[x:y]
            low, top = group[0], group[-1]
            assert len(group) <= b
            if top-low+1 > D:
                recovered = group
                stats['long blocks'] += 1
            else:
                base = low//D*D
                assert base <= top < base+2*D
                stats['two groups'] += top >= base+D
                recovered = [top]
                h = top
                v = rs[h][0]
                while h != low:
                    assert low <= v < h
                    if v in turns:
                        v = rs[v][2]
                    else:
                        if h-v <= b:
                            accept = v in boundary[h]
                        else:
                            accept = far.get(v) == h
                            stats['sparse recovery'] += accept
                        if accept:
                            recovered.insert(0, v)
                            h = v
                        v = rs[v][0]
                assert recovered == group
                stats['short blocks'] += 1
            winner = next(i for i in recovered if hits(words[rs[i][2]][:size[i]]))
            assert pos[winner]+words[rs[winner][2]].index(lab) == w.index(lab, p, q)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    for b in (2, 4, 8):
        for _ in range(30):
            trial(b, 128)
    print(dict(stats))
    assert all(stats.values())
