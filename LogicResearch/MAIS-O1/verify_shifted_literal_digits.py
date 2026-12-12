"""Exact shift tables and actual short literal formula comparisons."""
from collections import Counter
from random import Random
import sys

from verify_binary_column_suffixes import make_rows
from verify_literal_pair_formulas import compile_pair, evaluate
from verify_sparse_event_differences import OFF, ON


def T(x):
    return x.bit_count() & 1


def read(five):
    ties = [i for i in range(4) if five[i] == five[i+1]]
    assert ties and all(i % 2 == ties[0] % 2 for i in ties)
    return 1-ties[0] % 2


def table(stats):
    for h in (1, 2, 4):
        n = 4
        # Only this short replay trims the common table and template.
        N = 1 << (n+h)
        P = 5 << h
        for y in range(1 << n):
            for b in range((n+h-1)//h):
                Y = y >> (b*h)
                B = (b+y) % 4
                A = B+Y
                flips = [(OFF, 0, T(i) ^ (T(i+1) if i+1 < N else 0))
                         for i in range(N)]
                zero = (OFF, 0, 0)
                first = [zero]*B+flips+[zero]*(A+P)
                answers = []
                for t in range(5):
                    template = [zero]*P
                    if t == 0:
                        template[0] = (ON, T(0), 0)
                    else:
                        for r in range(h):
                            template[t << r] = (r, T(0), 0)
                    second = [zero]*A+template+[zero]*(B+N)
                    assert len(first) == len(second)
                    hit, value = compile_pair(first, second)
                    row = []
                    for r in range(h):
                        assert 0 <= Y+(t << r) < N
                        assert evaluate(hit, 1 << r)
                        row.append(evaluate(value, 1 << r))
                        assert row[-1] == T(Y+(t << r))
                        stats["literal table reads"] += 1
                    answers.append(row)
                for r in range(h):
                    assert read([a[r] for a in answers]) == (y >> (b*h+r)) & 1
                    stats["literal digit recoveries"] += 1


def long_cases(stats):
    rng = Random(100922)
    for n in (1, 5, 11, 27, 63, 104, 255, 513):
        val, edges, rows = make_rows(n, rng)
        m = n+len(val)+len(rows)+2
        h = 1
        while h*h < m:
            h *= 2
        blocks = []
        N = 1 << (n+h+4)
        for u in range(0, n, h):
            rem = (1 << u)-1
            shifted = [0, int(u == 0)]
            for i, j in edges:
                carry = int((val[i] & rem)+(val[j] & rem) > rem)
                shifted.append(shifted[i]+shifted[j]+carry)
                stats["nonzero carries"] += carry
            assert shifted == [x >> u for x in val]
            block = []
            for i, j in rows:
                A = shifted[i]
                borrow = int((val[i] & rem) < (val[j] & rem))
                B = shifted[j]+borrow
                assert A-B == (val[i]-val[j]) >> u
                stats["nonzero borrows"] += borrow
                block.append((A, B))
            blocks.append(block)
        for trial in range(12):
            for idx, (i, j) in enumerate(rows):
                k = (trial+idx) % n if trial < 3 else rng.randrange(n)
                b, r = divmod(k, h)
                candidates = []
                for block in blocks:
                    A, B = block[idx]
                    coords = [A+(t << r)-B for t in range(5)]
                    assert all(0 <= x < N for x in coords)
                    candidates.append(read(list(map(T, coords))))
                assert candidates[b] == ((val[i]-val[j]) >> k) & 1
                stats["heterogeneous queries"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    sys.setrecursionlimit(6000)
    stats = Counter()
    table(stats)
    long_cases(stats)
    assert stats["nonzero carries"] and stats["nonzero borrows"]
    print(dict(stats))
