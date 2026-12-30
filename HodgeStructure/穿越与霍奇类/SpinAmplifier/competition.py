"""Exact costs of convex combinations of the two Kummer families."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from kummer_packets import packet, words, points

if not __debug__:
    raise RuntimeError("Run without -O.")


def chi(alpha, x):
    return (-1)**((alpha & x).bit_count())


def signed(v):
    word = words[v]
    shift = word.bit_count() == 10
    return [(-1)**(((word >> x) & 1) ^ shift) for x in points]


def dual(A, alpha):
    return sum(1 << i for i in range(4) if chi(alpha, A[1 << i]) < 0)


def check_supports():
    count = Counter()
    for v, A in packet().items():
        s = signed(v)
        for c, e in combinations(points, 2):
            neg = [j for j in points if s[j ^ c] == s[j ^ e] == -1]
            assert len(neg) == 2 and neg[0] ^ neg[1] == c ^ e
            # Sixteen times the first row of the four-atom average.
            row = [4*int(x in (c, e))+sum(s[j ^ x] for j in neg) for x in points]
            sigma = row[0]-1
            assert sigma in (-1, 1)
            alpha = sum(1 << i for i in range(4) if row[1 << i]-1 != sigma)
            beta = dual(A, alpha)
            assert alpha and beta
            assert row == [1+sigma*chi(alpha, x) for x in points]
            count[alpha, beta, sigma] += 1
        # Star with six leaves. Sixteen times each first row entry is one.
        assert all(s[x] + 2*int(s[x] < 0) == 1 for x in points)
    assert len(count) == 210 and set(count.values()) == {16}
    assert sum(count.values()) == 3360
    print("108 PASS. 210 signed targets, 16 supports each, 3360 exact four-atom means.")


def gram_cost(p, q, negative):
    n = p+q
    rows = [[F(16*(i == j)) for j in range(n)] + [F(1)] for i in range(n)]
    for i, j in product(range(p), range(q)):
        rows[i][p+j] = rows[p+j][i] = F(-4 if (i, j) in negative else 4)
    for i in range(n):
        assert rows[i][i] > 0
        rows[i] = [v/rows[i][i] for v in rows[i]]
        for j in range(n):
            if i != j:
                rows[j] = [v-rows[j][i]*w for v, w in zip(rows[j], rows[i])]
    x = [row[-1] for row in rows]
    assert min(x) > 0
    return 1/sum(x)


def check_cost():
    L = [None, F(16), F(6), F(7, 2), F(2), F(12, 7), F(22, 17), F(1)]
    for n in range(2, 8):
        assert min(1/(1/L[j] + 1/L[n-j]) for j in range(1, n)) > L[n]
    for n in (2, 3, 5, 6, 7):
        assert gram_cost(n-1, 1, {(j, 0) for j in range(n-1)}) == L[n]
    for p, q, missing, bound in (
        (2, 2, [], F(2)),
        (3, 2, [(2, 1)], F(7, 4)),
        (4, 2, [(2, 1), (3, 1)], F(3, 2)),
        (4, 2, [(2, 1), (3, 0)], F(8, 5)),
        (3, 3, [(1, 0), (2, 1)], F(10, 7)),
    ):
        negative = set(product(range(p), range(q))) - set(missing)
        assert gram_cost(p, q, negative) == bound >= L[p+q]
    print("109 PASS. Mixed squared norms:", ", ".join(map(str, L[1:])))


if __name__ == "__main__":
    check_supports()
    check_cost()
