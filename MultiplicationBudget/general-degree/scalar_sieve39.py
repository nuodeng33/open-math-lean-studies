"""Independent polynomial check of the head sieve. No dependency on repository code."""

from math import comb

p = 1009
if not __debug__:
    raise RuntimeError("enable assertions")

# For each history use the two implicit opening pairs 1.1 and 2.2.
histories = """
17 4.4 8.4 12.12 12.12:16 16.16 32.24
18 4.4 8.4 12.4 16.16 16.16:24 32.24
22 4.4 8.8 16.8 24.24 24.24:28 28.28
23 4.4 8.4 12.12 12.12:16 24.16 40.16
24 4.4 8.4 12.12 12.12:16 16.12 28.28
25 4.4 8.4 12.4 16.12 16.12:24 28.28
28 4.4 8.8 16.4 20.20 20.20:36 40.16
29 4.4 8.8 16.4 20.20 20.20:36 36.20
30 4.4 8.4 12.8 12.8:16 20.20 40.16
31 4.4 8.4 12.8 12.8:16 20.16 36.20
32 4.2 6.2 8.8 16.16 16.16:24 32.24
35 4.4 8.4 12.12 24.24 24.24:36 48.8
36 4.4 8.4 12.12 24.24 24.24:32 32.24
37 4.4 8.4 12.12 24.24 24.24:28 28.28
38 4.4 8.4 12.12 12.12:20 24.24 48.8
39 4.4 8.4 12.12 12.12:20 24.20 44.12
40 4.4 8.4 12.12 12.12:20 24.12 36.20
41 4.4 8.4 12.12 12.12:20 24.8 32.24
42 4.4 8.4 12.12 12.12:20 20.12 32.24
43 4.4 8.4 12.12 12.12:20 24.4 28.28
44 4.4 8.4 12.12 12.12:20 20.8 28.28
45 4.4 8.4 12.12 12.12:14 14.14 28.28
46 4.4 8.4 12.8 20.20 20.20:28 28.28
47 4.4 8.4 12.2 14.14 14.14:26 28.28
48 4.4 8.2 10.4 14.14 14.14:24 28.28
49 4.2 6.2 8.6 14.14 14.14:22 28.28
52 4.2 6.4 10.10 10.10:16 20.20 40.16
53 4.2 6.4 10.10 10.10:16 20.16 36.20
54 4.2 6.4 10.4 14.14 14.14:24 28.28
55 4.2 6.1 7.7 14.14 14.14:21 28.28
56 4.1 5.5 10.4 14.14 14.14:24 28.28
57 4.1 5.4 9.5 14.14 14.14:23 28.28
"""


def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] = (c[i + j] + x * y) % p
    return c


def plus(a, b, m=1):
    c = a.copy() + [0] * max(0, len(b) - len(a))
    for i, x in enumerate(b):
        c[i] = (c[i] + m * x) % p
    return c


def center(a, c):
    return [
        sum(comb(j, i) * c ** (j - i) * a[j] for j in range(i, len(a)))
        * pow(a[-1], -1, p)
        % p
        for i in range(len(a))
    ]


def triple(a):
    return a[-3], a[-4], (a[-6] - a[-3] * a[-4]) % p


def test(indices):
    seed = 42

    def rand():
        nonlocal seed
        seed = seed * 48271 % 2147483647
        return seed % p

    space = {1: [0, 1]}

    def form(A):
        f = []
        for j, x in A.items():
            f = plus(f, space[j], x)
        return f

    for i, v in enumerate(["1.1", "2.2", *indices]):
        if i == 4:
            seed = 271
        m, _, q = v.partition(":")
        a, b = map(int, m.split("."))
        A = {a: 1, **{j: rand() for j in space if j < a}}
        B = {b: 1, **{j: rand() for j in space if j < b}}
        if q:
            z = int(q)
            # Eliminate in descending degree by the actual products.
            for j in sorted((j for j in B if j < b and j + a > z), reverse=True):
                err = plus(mul(form(A), form(B)), space[a + b], -1)
                B[j] = (B[j] - err[a + j] * pow(space[a][-1] * space[j][-1], -1, p)) % p
            f = plus(mul(form(A), form(B)), space[a + b], -1)
            assert not any(f[z + 1 :]) and f[z] != 0
            space[z] = f[: z + 1]
        else:
            space[a + b] = mul(form(A), form(B))
            assert space[a + b][-1]
    y = plus([rand()], form({j: rand() for j in space}))
    c = -y[55] * pow(y[56] * 56, -1, p) % p
    N = center(y, c)
    Q = center(space[4], c)
    assert N[55] == 0
    if Q[3]:
        return "quartic", Q[3]
    H = center(space[8], c)
    assert H[7] == 0 and indices[0] == "4.4"
    a, b, w = [(r - 5 * s) % p for r, s in zip(triple(N), triple(H), strict=True)]
    return "zero slope", (4 * w + a * b) % p


if __name__ == "__main__":
    left = []
    oblique = []
    for row in histories.strip().splitlines():
        i, *steps = row.split()
        k, v = test(steps)
        if k == "quartic":
            oblique.append(int(i))
        elif not v:
            left.append(int(i))
        print(i, k, v)
    assert len(oblique) == 11 and left == [35, 36, 38, 39, 40, 41, 42]
    print("PASS")
