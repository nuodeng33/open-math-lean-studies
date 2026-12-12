"""Persistent boundary trees for END-RESERVES.md, with assertions."""
from random import Random
from collections import Counter

counts = Counter()


class Node:
    def __init__(self, left, right, balanced):
        self.a, self.b = left, right
        self.n = length(left)+length(right)
        self.h = 1+max(height(left), height(right)) if balanced else None
        if balanced:
            assert abs(height(left)-height(right)) <= 1
        counts["balanced" if balanced else "ordinary"] += 1


def length(t):
    return t.n if isinstance(t, Node) else int(t is not None)


def height(t):
    return t.h if isinstance(t, Node) else (0 if t is None else 1)


def make(a, b, balanced=True):
    if a is None or b is None:
        return a if b is None else b
    return Node(a, b, balanced)


def restore(a, b):
    if height(a) > height(b)+1:
        if height(a.a) >= height(a.b):
            return make(a.a, make(a.b, b))
        return make(make(a.a, a.b.a), make(a.b.b, b))
    if height(b) > height(a)+1:
        if height(b.b) >= height(b.a):
            return make(make(a, b.a), b.b)
        return make(make(a, b.a.a), make(b.a.b, b.b))
    return make(a, b)


def join(a, b):
    if a is None or b is None:
        return make(a, b)
    if height(a) > height(b)+1:
        return restore(a.a, join(a.b, b))
    if height(b) > height(a)+1:
        return restore(join(a, b.a), b.b)
    return make(a, b)


def split(tree, pos):
    assert height(tree) is not None and 0 <= pos <= length(tree)
    if pos == 0:
        return None, tree
    if pos == length(tree):
        return tree, None
    if pos <= length(tree.a):
        x, y = split(tree.a, pos)
        return x, join(y, tree.b)
    x, y = split(tree.b, pos-length(tree.a))
    return join(tree.a, x), y


def portion(tree, l, r):
    assert 0 <= l <= r <= length(tree)
    if l == 0 and r == length(tree):
        return tree
    return split(split(tree, r)[0], l)[1]


def at(t, x):
    assert 0 <= x < length(t)
    while isinstance(t, Node):
        if x < length(t.a):
            t = t.a
        else:
            x -= length(t.a)
            t = t.b
    return t


def compile_words(rows, sizes):
    reserve = [1]*len(rows)
    for i in reversed(range(len(rows))):
        for j, l, r in rows[i]:
            k = min(r, sizes[j]-l, max(l, sizes[j]-r))
            reserve[j] = max(reserve[j], reserve[i]+k)
    words = []
    inputs = []
    for i, row in enumerate(rows):
        if not row:
            words.append([str(i)])
            inputs.append(str(i))
            continue
        n, d = sizes[i], reserve[i]
        cuts = [0, n] if n <= 2*d else [0, d, n-d, n]
        record = []
        for k in range(len(cuts)-1):
            x, lo = None, 0
            mid = k == 1 and len(cuts) == 4
            for j, a, b in row:
                p, q = max(a, a+cuts[k]-lo), min(b, a+cuts[k+1]-lo)
                lo += b-a
                if p >= q:
                    continue
                start = 0
                for index, part in enumerate(words[j]):
                    end = start+length(part)
                    left, right = max(p, start), min(q, end)
                    if left < right:
                        if index == 1 and len(words[j]) == 3:
                            assert mid and left == start and right == end
                            counts["unbroken middles"] += 1
                        sub = portion(part, left-start, right-start)
                        x = make(x, sub, False) if mid else join(x, sub)
                    start = end
            assert length(x) == cuts[k+1]-cuts[k]
            record.append(x)
        words.append(record)
        x = None
        for part in record:
            x = make(x, part, False)
        inputs.append(x)
    return inputs


def original(rows, i, p):
    while rows[i]:
        for j, a, b in rows[i]:
            if p < b-a:
                i, p = j, p+a
                break
            p -= b-a
        else:
            raise AssertionError("bad coordinate")
    assert p == 0
    return str(i)


def run(rng, deep):
    rows, sizes = [[] for _ in range(6)], [1]*6
    for i in range(6, 106 if deep else 35):
        parts = []
        for index in range(rng.randint(2, 4)):
            j = i-1 if deep and index < 2 else rng.randrange(i)
            n = sizes[j]
            mode = 0 if deep and index < 2 else rng.randrange(4)
            if mode == 0:
                d = min(n//4, 17)
                a, b = rng.randint(0, d), n-rng.randint(0, d)
            else:
                d = min(n, rng.randint(1, 20))
                if mode == 3 and not deep:
                    a = rng.randrange(n)
                    b = rng.randint(a+1, n)
                else:
                    start = n-d if mode == 2 else 0
                    a = start+rng.randrange(d)
                    b = rng.randint(a+1, start+d)
            parts.append((j, a, b))
        rows.append(parts)
        sizes.append(sum(b-a for j, a, b in parts))
    actual = compile_words(rows, sizes)
    counts["max bits"] = max(counts["max bits"], max(sizes).bit_length())
    for i, tree in enumerate(actual):
        n = sizes[i]
        assert length(tree) == n
        positions = (range(n) if n <= 240 else
                     [0, n-1]+[rng.randrange(n) for _ in range(16)])
        for pos in positions:
            assert at(tree, pos) == original(rows, i, pos)
            counts["letters"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    rng = Random(7615)
    for i in range(50):
        run(rng, i % 3 == 0)
    assert counts["unbroken middles"] and counts["max bits"] > 60
    print(dict(counts))
