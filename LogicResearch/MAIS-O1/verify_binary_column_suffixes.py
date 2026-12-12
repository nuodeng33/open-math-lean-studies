"""Finite checks for BINARY-COLUMN-SUFFIXES.md, without generating PA files."""
from collections import Counter
from math import isqrt
from random import Random

BLANK = (0, 0)


def binary_word(n):
    row = []
    for i in range(1, n+1):
        row = row+[(i, 1)]+[BLANK]*(n-i)+row+[(i, 0)]
        assert len(row) == (n << i)-(n-i)
    return row


def scan(row, mask):
    for i, payload in row:
        if i and (mask >> (i-1)) & 1:
            return 1, payload
    return 0, 0


def reference(y, mask):
    if not mask:
        return 0, 0
    return 1, int(bool(y & (mask & -mask)))


def check_literal(stats):
    for n in range(1, 9):
        w = binary_word(n)
        for t in range(1 << n):
            for j, tok in enumerate(w[n*t:n*(t+1)]):
                expected = BLANK if (t+1) % (1 << j) else (j+1, 1-((t >> j) & 1))
                assert tok == expected
            y = (1 << n)-1-t
            suffix = w[-n*(y+1):]
            for mask in range(1 << n):
                assert scan(suffix, mask) == reference(y, mask)
                stats["suffix-mask scans"] += 1


def first_marker(n, target, start):
    """Find the earliest target in U_n at or after start, skipping whole copies."""
    def find(i, p):
        if i < target or p >= (n << i)-(n-i):
            return None
        a = (n << (i-1))-(n-i+1)
        if p < a:
            left = find(i-1, p)
            if left is not None:
                return left
        if target == i and p <= a:
            return 1
        right = find(i-1, max(0, p-(n << (i-1))))
        if right is not None:
            return right
        return 0 if target == i else None
    return find(n, start)


def make_rows(n, rng):
    # Addition graph 0, 1, then ordered pairs of earlier indices.
    edges, val = [], [0, 1]
    def add(i, j):
        edges.append((i, j))
        val.append(val[i]+val[j])
        return len(val)-1
    small = [0, 1]
    for _ in range(n-1):
        small.append(add(small[-1], small[-1]))
    for _ in range(3*n):
        i, j = rng.choices(small, k=2)
        t = add(i, j)
        if val[t] < (1 << n):
            small.append(t)
    # Include the highest admissible value, and use large cancelling offsets.
    top = 0
    for _ in range(n):
        top = add(add(top, top), 1)
    huge = top
    for _ in range(n+2):
        huge = add(huge, huge)
    rows = []
    for y in [0, top] + rng.choices(small, k=n):
        b = add(huge, rng.choice(small))
        rows.append((add(y, b), b))
    return val, edges, rows


def selected_block(n, val, edges, rows, k):
    """Recover a common bit k from static incoming carries and borrows."""
    h = isqrt(n-1)+1
    p = k//h*h
    mask = (1 << h)-1
    low = (1 << p)-1
    block = [0, int(p == 0)]
    for i, j in edges:
        carry = int((val[i] & low)+(val[j] & low) > low)
        block.append((block[i]+block[j]+carry) & mask)
    out = []
    for i, j in rows:
        borrow = int((val[i] & low) < (val[j] & low))
        out.append(((block[i]-block[j]-borrow) >> (k-p)) & 1)
    return out


def check_large(stats, rng):
    for n in (1, 2, 5, 12, 31, 64, 127):
        val, edges, rows = make_rows(n, rng)
        P = sum(val[a] for a, _ in rows)
        for k in range(n):
            bits = selected_block(n, val, edges, rows, k)
            for (i, j), bit in zip(rows, bits, strict=True):
                a, b = val[i], val[j]
                y = a-b
                assert 0 <= y < 1 << n
                start = n*((1 << n)+b)-n*(a+1)
                assert first_marker(n, k+1, start) == bit == ((y >> k) & 1)
                for d in (1, 3):
                    opened = d*n*(P+(1 << n)+b)+1
                    matched = d*n*(a+1)+1
                    tail = d*n*((P-a)+(1 << n)-1+b)
                    assert opened-matched == tail == d*(n*P+start)
                stats["signed digit checks"] += 1


def spell(letters, boolean):
    # Negation, implication with a complete left child, universal binding.
    # Side 0 denotes the tautology T, and positives are atom indices.
    neg = ("neg", 0)
    pending = []
    for i, payload in letters:
        imp = ("imp", i)
        if boolean:
            pending.extend([imp, neg, neg] if not i or payload else [neg, imp, neg])
        elif i:
            pending.append(imp if payload else ("all", i))
        else:
            pending.append(neg)
    pending.append(neg)
    return pending


def boolean_value(ops, mask, star):
    v = (not star) or star
    for op, index in reversed(ops):
        if op == "neg":
            v = not v
        else:
            assert op == "imp"
            premise = not (mask >> (index-1)) & 1 if index else (not star) or star
            v = (not premise) or v
    return int(v)


def free_names(ops):
    names = set()
    for op, index in reversed(ops):
        if op == "all":
            names.discard(index)
        elif op == "imp":
            names.add(index)
        else:
            assert op == "neg"
    return names


def check_syntax(stats, rng):
    for n in range(1, 7):
        w = binary_word(n)
        rows = [(y+rng.randrange(7), y) for y in range(1 << n)]
        pairs = [(a, a-y) for a, y in rows]
        P = sum(a for a, _ in pairs)
        for a, b in pairs:
            y = a-b
            # Keep the shared outside padding as a count. It lies before
            # the new maximal matched tree at the chosen opening/closing join.
            letters = w+[BLANK]*(n*b)
            assert scan(letters[-n*(a+1):], (1 << n)-1) == reference(y, (1 << n)-1)
            for d in (1, 3):
                opened = spell(letters, d == 3)
                closes = d*n*(a+1)+1
                assert len(opened) >= closes
                assert len(opened)+d*n*P-closes == d*n*((P-a)+(1 << n)-1+b)
                tree = opened[-closes:]
                if d == 1:
                    names = free_names(tree)
                    assert names == {i+1 for i in range(n) if (y >> i) & 1}
                    stats["free name outputs"] += n
                else:
                    for mask in range(1 << n):
                        for star in (False, True):
                            assert boolean_value(tree, mask, star) == reference(y, mask)[1]
                            stats["Boolean values"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    counts, random_source = Counter(), Random(172936)
    check_literal(counts)
    check_large(counts, random_source)
    check_syntax(counts, random_source)
    print(dict(counts))
