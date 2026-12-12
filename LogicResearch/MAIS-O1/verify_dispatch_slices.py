"""Weighted dispatch DAG tests for BOUNDARY-LEAF-CHARGE.md."""
from collections import Counter
from random import Random
from verify_signed_strided_lookup import Run, cut, join

stats = Counter()
rng = Random(811074)


def collect(root):
    seen = set()
    stack = [root]
    while stack:
        v = stack.pop()
        if v not in seen:
            seen.add(v)
            stack.extend(w for w, _, _ in v.parts)
    return seen


def address(root, i):
    assert 0 <= i < root.c
    d = w = 0
    while root.parts:
        for child, delta, weight in root.parts:
            if i < child.c:
                root = child
                d += delta
                w += weight
                break
            i -= child.c
        else:
            raise AssertionError("outside child")
    return root.target, i+d+root.d, w+root.w


def test_slice(v, a, b):
    trimmed = cut(v, a, b)
    new = collect(trimmed)-collect(v)
    leaves = sum(not x.parts for x in new)
    assert leaves <= 2
    assert len(new) <= 2*v.height
    for i in {0, b-a-1, (b-a)//2, rng.randrange(b-a)}:
        assert address(trimmed, i) == address(v, i+a)
        stats["sampled addresses"] += 1
    stats["slices"] += 1
    stats["two fresh leaves"] += leaves == 2
    stats["copied internal nodes"] += len(new)-leaves
    stats["new leaves"] += leaves
    return trimmed


def main():
    for d in (6, 17, 51, 104):
        v = Run(103, 12, -29, 7)
        for i in range(d):
            v = join((v, -7*i, i+1), (v, 3*i, 5*i))
        assert v.c == 103*(1 << d)
        assert len(collect(v)) == d+1
        assert test_slice(v, 0, v.c) is v
        test_slice(v, 1, v.c-1)
        for rep in range(12):
            v1 = v
            for level in range(11):
                start = rng.randrange(v1.c//4+1)
                end = v1.c-rng.randrange(v1.c//4+1)
                v1 = test_slice(v1, start, end)
                if level % 3 == 0:
                    v1 = join((v1, 10-level, 2), (v1, level, 3))
    assert stats["two fresh leaves"]
    print(dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
