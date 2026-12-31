"""Exact arithmetic for the three degree-eleven forms and their character counts.

Python standard library only. No period matrices or floating point arithmetic.
The character formulas, the Galois argument, and their geometric uses are
separate mathematical inputs, discussed in notes 1099 through 1105.
"""
from collections import defaultdict
from math import comb, factorial, prod

if not __debug__:
    raise SystemExit("Run without -O.")

P = 11
Q = P - 2
F = [2, 0, 2, 0, -2, 0, -2, 0, 0, -2, 0, 1]
G = [14] + F[1:]
H = [26] + F[1:]


def trim(a):
    a = [x % 3 for x in a]
    while a and a[-1] == 0:
        a.pop()
    return a


def product(a, b):
    c = [0] * (len(a) + len(b))
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            c[i + j] += u * v
    return trim(c)


def rem(a, b):
    a = trim(a)
    b = trim(b)
    assert b
    while len(a) >= len(b):
        u = a[-1] * pow(b[-1], -1, 3)
        for j in range(1, len(b) + 1):
            a[-j] -= u * b[-j]
        a = trim(a)
    return a


def coprime(a, b):
    while b:
        a, b = b, rem(a, b)
    return len(a) == 1


def frob_difference(k, b):
    x = [0, 1]
    for _ in range(k):
        x = rem(product(product(x, x), x), b)
    x += [0, 0]
    x[1] -= 1
    return trim(x)


def bareiss(a):
    """Exact determinant, with a row swap for a zero diagonal."""
    sign, prev = 1, 1
    for k in range(len(a) - 1):
        if a[k][k] == 0:
            i = next((r for r in range(k + 1, len(a)) if a[r][k]), None)
            if i is None:
                return 0
            sign = -sign
            a[k], a[i] = a[i], a[k]
        u = a[k][k]
        for i in range(k + 1, len(a)):
            for j in range(k + 1, len(a)):
                b, r = divmod(u * a[i][j] - a[i][k] * a[k][j], prev)
                assert r == 0
                a[i][j] = b
        prev = u
    return sign * a[-1][-1]


def disc(f):
    n = len(f) - 1
    assert f[n] == 1
    d = [i * f[i] for i in range(1, n + 1)]
    syl = [[0] * j + b[::-1] + [0] * (m - 1 - j)
           for b, m in ((f, n - 1), (d, n)) for j in range(m)]
    return (-1)**(n * (n - 1) // 2) * bareiss(syl)


def check_polynomials():
    a = [1, 0, 1]
    b = [-1, 0, 0, 0, 1, 0, 0, 0, 0, 1]
    assert all((x*x + 1) % 3 for x in range(3))
    assert not frob_difference(9, b)
    assert coprime(b, frob_difference(3, b))
    for h in (F, G, H):
        assert h[-1] == 1 and h[0] % 4 == 2 and all(t % 2 == 0 for t in h[:-1])
        assert trim(h) == product(a, b)
    d, e = disc(F), disc(G)
    assert disc(H) == -8446132187257605948230656
    print("Discriminants", d, e, disc(H), "residues mod 49", d % 49, e % 49)
    assert d == 4595344527315968 and e == 35474115841246526108672
    assert d % 49 == 13 and e % 49 == 28


def compositions(n, length):
    if length == 1:
        yield (n,)
        return
    for x in range(n + 1):
        for rest in compositions(n - x, length - 1):
            yield (x,) + rest


def distinct_labels(n):
    """At most Q slots. An excess of Q leaves one determinant and no pairs."""
    assert 1 <= n <= Q
    counts = defaultdict(int)
    seen = 0
    for u in compositions(n, P):
        seen += 1
        delta = tuple(u[i] - u[P - i] for i in range(1, (P + 1)//2))
        if any(x % Q for x in delta):
            continue
        multiplicity = factorial(n) // prod(factorial(x) for x in u)
        pair_dim = prod(factorial(min(u[i], u[P - i])) for i in range(1, (P + 1)//2))
        counts[delta] += multiplicity * pair_dim * (P - 1)**u[0]
    assert seen == comb(n + P - 1, P - 1)
    return counts


def partial_matching(n):
    return sum(factorial(n) // (factorial(n - 2*j) * factorial(j) * 2**j)
               * (P - 1)**(n - j) for j in range(n//2 + 1))


def check_counts():
    zero = (0,) * ((P - 1)//2)
    for n in range(1, Q + 1):
        table = distinct_labels(n)
        assert table[zero] == partial_matching(n)
        if n < Q:
            assert len(table) == 1
    one = table[zero]
    both = sum(value * table[tuple(-x for x in key)] for key, value in list(table.items()))
    assert len(table) == P and all(table[d] == 1 for d in table if d != zero)
    assert both == one**2 + (P - 1)
    a = partial_matching(1)
    assert (a**3, partial_matching(2)*a, partial_matching(3)) == (1000, 1100, 1300)
    print("Three slots", a**3, partial_matching(2)*a, partial_matching(3))
    print("Nine slots", one)
    print("Nine plus nine", one**2, both, "difference", both - one**2)
    print("PASS")


if __name__ == "__main__":
    check_polynomials()
    check_counts()
