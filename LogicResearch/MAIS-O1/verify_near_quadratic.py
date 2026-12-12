"""Independent structural tests for NEAR-QUADRATIC-CONVERSION.md §§4–5.
These compare finite words to explicit parses. No PA proof-length claims.
"""
from random import Random

rng = Random(109)
labels = ("P", "Q", "v0", "v1", "not", "all0", "all1", "imp")
arity = dict(zip(labels, (0, 0, 0, 0, 1, 1, 1, 2)))


def tree(depth):
    token = rng.choice(labels if depth else labels[:4])
    return (token,) + sum((tree(depth-1) for _ in range(arity[token])), ()) + (")",)


def pieces(word):
    # Directly split the original Euler word by unmatched delimiter positions.
    closing, opening = [], []
    for k, x in enumerate(word):
        if x != ")":
            opening.append(k)
        elif opening:
            opening.pop()
        else:
            closing.append(k)
    ends = [-1] + closing + opening + [len(word)]
    forests = [word[a+1:b] for a, b in zip(ends, ends[1:])]
    l = len(closing)
    return ([(word[k], f) for k, f in zip(opening, forests[l+1:])],
            forests[:l][::-1], forests[l])


def join(left, right):
    U, V, M = left
    R, S, T = right
    j = min(len(U), len(S))
    u, v = len(U)-j, len(S)-j
    inside = ()
    for i in reversed(range(j)):
        op, forest = U[u+i]
        inside = (op,) + forest + inside + S[v+i] + (")",)
    D = (U[u-1][1] if u else M) + inside + (S[v-1] if v else T)
    if u:
        return U[:u-1]+[(U[u-1][0], D)]+R, V, M
    if v:
        return R, S[:v-1]+[D]+V, T
    return R, V, D


def binder(U, var):
    return next((j+1 for j, (x, _) in enumerate(U) if x == var), float("inf"))


def fragments():
    counts = [0, 0, 0]
    for _ in range(800):
        w = tree(8)
        for i, j, k in (sorted(rng.choices(range(len(w)+1), k=3)) for _ in range(60)):
            left, right = pieces(w[i:j]), pieces(w[j:k])
            direct = pieces(w[i:k])
            assert join(left, right) == direct
            keep = max(0, len(left[0])-len(right[1]))
            counts[(len(left[0]) > len(right[1]))-(len(left[0]) < len(right[1]))+1] += 1
            for var in ("all0", "all1"):
                a, b = binder(left[0], var), binder(right[0], var)
                assert binder(direct[0], var) == (a if a <= keep else keep+b)
    assert min(counts) > 0
    print("fragment joins (more closes, equal, more opens):", counts)


def summaries(rules, target):
    out = [(0, None, 0)]
    for a, cut, mid, b in rules[1:]:
        n, left, _ = out[a]
        assert 0 <= cut <= n
        size, right, _ = out[b]
        first = left if left is not None and left < cut else None
        if first is None and mid == target:
            first = cut
        if first is None and right is not None:
            first = cut + int(mid is not None) + right
        # Store the parity of the retained prefix as the annotation.
        prefix = query(rules, out, a, cut, cut, target)[1]
        out.append((cut+int(mid is not None)+size, first, prefix ^ (mid == 1) ^ out[b][2]))
    return out


def query(rules, table, i, start, end, target):
    """Return interval-first target and parity of ones before start.
    Independent scan of the descent using stored prefix annotations.
    """
    pos, parity, answer = 0, 0, None
    while i:
        a, cut, mid, b = rules[i]
        left_end = pos+cut
        after = left_end+int(mid is not None)
        if start < left_end:
            first = table[b][1]
            candidate = left_end if mid == target else (None if first is None else after+first)
            if candidate is not None and candidate < end:
                answer = candidate
            end, i = min(end, left_end), a
        else:
            parity ^= table[i][2] ^ (mid == 1) ^ table[b][2]
            if start < after:
                first = table[b][1]
                candidate = left_end if mid == target else (None if first is None else after+first)
                if candidate is not None and candidate < end:
                    answer = candidate
                break
            parity ^= (mid == 1)
            pos, i = after, b
    return answer, parity


def streams():
    comparisons = 0
    for _ in range(100):
        rules, words = [None], [()]
        for i in range(1, 61):
            a, b = rng.randrange(i), rng.randrange(i)
            cut = rng.randrange(len(words[a])+1)
            mid = rng.choice([None, 0, 1, 2])
            rules.append((a, cut, mid, b))
            words.append(words[a][:cut]+(() if mid is None else (mid,))+words[b])
        for t in range(3):
            table = summaries(rules, t)
            for i, word in enumerate(words):
                assert table[i][0] == len(word)
                assert table[i][2] == word.count(1) % 2
                for _ in range(6):
                    p, h = sorted(rng.choices(range(len(word)+1), k=2))
                    expected = word.index(t, p, h) if t in word[p:h] else None
                    assert query(rules, table, i, p, h, t) == (expected, word[:p].count(1) % 2)
                    comparisons += 1
    rules = [None, (0, 0, 1, 0)]
    for i in range(1, 161):
        rules.append((i, 2**(i-1), None, i))
    table = summaries(rules, 1)
    assert query(rules, table, 161, 2**160-1, 2**160, 1) == (2**160-1, 1)
    print("interval-first and prefix-parity checks:", comparisons, "plus length 2^160")


if __name__ == "__main__":
    fragments()
    streams()
