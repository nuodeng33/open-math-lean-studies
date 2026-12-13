"""Finite checks of DENSE-PREFIX-POSITIONS.md. Run with python -B."""
from collections import Counter
from random import Random

from verify_right_turn_tables import decomposition


stats = Counter()
rng = Random(691154)


def grammar(n, alphabet, random=rng):
    words = [[i] for i in range(alphabet)]
    rules = [None] * alphabet
    for v in range(alphabet, n):
        r = max(0, v - random.choice((1, 1, 1, 1, 2, 3, 10, 15)))
        a = random.randrange(v if random.random() < 0.30 else alphabet)
        cut = len(words[a])
        if random.random() < 0.15:
            cut = random.randint(1, cut)
        words.append(words[a][:cut] + words[r])
        rules.append((a, cut, r))
    for v in range(n):
        if len(words[v]) > 1:
            cut = random.randint(1, len(words[v]))
            rules.append((v, cut, random.randrange(alphabet)))
            words.append(words[v][:cut] + [rules[-1][2]])
    return rules, words


def check(rs, words, A, T, U):
    before = {k: words[rule[0]][:rule[1]] for k, rule in enumerate(rs) if rule}
    first = {k: {c: words[rule[2]].index(c) for c in set(words[rule[2]])}
             for k, rule in enumerate(rs) if rule}
    rank = {k: {c: r for r, c in enumerate(part)} for k, part in before.items()}
    requests = {}
    early = set()
    for h, left in before.items():
        end = len(left)
        pos, path, eligible = 0, [], []
        v = rs[h][0]
        while v >= h - A and rs[v]:
            child, cut, other = rs[v]
            if pos + cut >= end:
                v = child
                continue
            pos += cut
            k, v = v, other
            piece = left[pos:]
            assert piece == words[v][:end - pos]
            labels = sorted(set(piece), key=lambda c: (rank[k].get(c, -1), c))
            used = False
            union = set()
            for start in sorted({pos - cut, pos - 1, rng.randrange(pos - cut, pos)}):
                order = [j for j, _, _ in decomposition(rs, h, start, end + 1)[1]]
                assert order[:2] == [h, k]
                fresh = set(piece) - set(left[start:pos])
                assert fresh == set(labels[:len(fresh)])
                if len(fresh) <= U:
                    union |= fresh
                    used = True
            path.append((k, pos))
            if used:
                eligible.append(k)
                requests[k, h] = union
                assert len(union) <= U
                assert set(piece) - set(before[k]) <= union
        origin = dict(path)
        selected = {(h-1-k)//T: k for k in eligible}  # descending traversal
        assert len(selected) <= (A+T-1)//T
        stats["selected turns"] += len(selected)
        for k in eligible:
            s = selected[(h-1-k)//T]
            if k == s:
                continue
            assert 0 < k-s < T
            for c in requests[k, h]:
                at = left.index(c, origin[k])
                if at >= origin[s]:
                    assert c not in before[s] and c in requests[s, h]
                    restored = first[s][c] + origin[s] - origin[k]
                    stats["via selected turn"] += 1
                else:
                    j, stop = next((j, stop) for j, stop in path
                                   if k > j >= s and stop > at)
                    assert stop - len(before[j]) <= at and c in before[j]
                    allowed = sorted(set(before[j]),
                                     key=lambda x: (rank[k].get(x, -1), x))[:U]
                    assert c in allowed
                    early.add((k, j, c))
                    restored = first[k][c]
                    stats["via earlier left piece"] += 1
                assert restored == first[k][c] == at - origin[k]
    assert len(early) <= len(rs)*T*U
    assert len(requests) <= len(rs)*A
    stats["used pairs"] += len(requests)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for A, T, U in ((20, 1, 5), (33, 33, 7), (40, 2, 6), (48, 4, 10), (30, 3, 4), (75, 5, 7)):
        for _ in range(30):
            check(*grammar(112, 10), A, T, U)
    print(dict(stats))
    assert all(stats.values())
