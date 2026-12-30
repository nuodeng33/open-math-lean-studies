"""Integer checks for fixed covers and the first few residue fields."""

from math import gcd, isqrt
from itertools import product, combinations


def prime(l):
    return l > 1 and all(l % p for p in range(2, isqrt(l)+1))


def find(p, f, w):
    q = p**f
    if p == 2:
        start, step = ((3, 4) if w == 2 else (5, 8))
        while start == 3 or (start-1) % (q-1) or not prime(start):
            start += step
        assert ((start-1) % (2**(w-1)) == 0 and (start-1) % (2**w) != 0)
        assert (start-1) % (q-1) == 0
        return 3 * start
    start, step = 1 + (q-1) * p**(w-1), 2 * (q-1) * p**w
    assert gcd(start, step) == 1
    while not prime(start):
        start += step
    h = (start-1)//2
    assert h % (p**(w-1)) == 0 and h % (p**w) != 0
    assert h % (q-1) == (q-1)//2
    return start


def add(*xs):
    return tuple(map(sum, zip(*xs)))


def scale(c, z):
    return tuple(c*x for x in z)


def mul(a, b):
    n = len(a)
    assert n == len(b)
    return tuple(sum(x * b[(j-i) % n] for i, x in enumerate(a)) for j in range(n))


def power(a, n):
    t = (1,) + (0,) * (len(a)-1)
    for _ in range(n):
        t = mul(t, a)
    return t


def check(w, n, L):
    h = 3**(w-1)
    g = 3 if w == 2 else 2
    assert len({pow(g, j, 2*h+1) for j in range(2*h)}) == 2*h
    unit = (1,) + (0,) * (h-1)
    A = (1,) * h
    B = tuple(3 * int(i % 3 == 0) - 1 for i in range(h))
    C = add(scale(h, unit), scale(-1, A), scale(-1, B))
    groups = [A, B] if w == 2 else [A, B, C]
    assert add(*groups) == scale(h, unit)
    assert max(sum(map(abs, v)) for v in groups) <= 12
    for i, j in combinations(groups, 2):
        assert not any(mul(i, j))
    for t in groups:
        assert mul(t, t) == scale(h, t)
    Q = h * ((12*L+1)//h+1)
    b = Q+1
    X, Y = scale(Q//h, A), scale(Q//h, B)
    N = n+w-1
    z = [add(power(X, j+1), power(Y, N+1-j), scale(b**j, C)) for j in range(N+1)]
    for j in range(w-1, N):
        lhs = z[j]
        rhs = add(mul(power(X, j), z[0]), mul(power(Y, N-j), z[N]))
        if w == 3:
            lhs = add(lhs, scale(-(b**(j-1)), z[1]))
            rhs = add(rhs, scale(-(b**(j-1)), add(mul(X, z[0]), mul(power(Y, N-1), z[N]))))
        assert lhs == rhs
    for indices in combinations(range(N+1), w):
        for residues in product(range(3), repeat=w):
            if residues[0] or residues[-1]:
                continue
            if w == 3 and sum(t * b**j for j, t in zip(indices, residues)) % 3:
                continue
            assert not any(residues)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    for w in (2, 3):
        values = {p**f: find(p, f, w)
                  for p, f in product((2, 3, 5, 7), (1, 2, 3))}
        print("Sample covering degrees at width", w, values)
        for n in (1, 2, 5, 11, 19):
            for L in (1, 3, 13):
                check(w, n, L)
        print("Explicit integer relations verified at width", w)
