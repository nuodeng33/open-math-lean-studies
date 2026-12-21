"""Rank of the first registers modulo X^a throughout the degree-42 box.

Importing seven_reverse also verifies its full contraction certificate.
"""

from itertools import permutations

from seven_reverse import O, S, Z, box, c4, d, negative, p, plus, q, t6, times


def det(rows):
    result = Z
    for perm in permutations(range(len(rows))):
        t = O
        for i, row in enumerate(rows):
            t = times(t, row[perm[i]])
            if sum(perm[h] > perm[i] for h in range(i)) % 2:
                t = negative(t)
        result = plus(result, t)
    return result


def entry(A, i):
    return box[A[i]] if i < len(A) else Z


def check(a, cols):
    assert len(cols) == a - 3
    x = det([[entry(col, i) for col in cols] for i in range(3, a)])
    print(
        "mod X^",
        a,
        "minor between",
        (x[0] - x[1]) * 10**9 // S,
        "and",
        -((x[0] + x[1]) * (-(10**9)) // S),
        "in units of 10^-9",
    )
    assert abs(x[0]) > x[1]


check(6, [c4, d, p])
check(7, [c4, t6, d, p])
check(8, [c4, t6, d, p, q])
