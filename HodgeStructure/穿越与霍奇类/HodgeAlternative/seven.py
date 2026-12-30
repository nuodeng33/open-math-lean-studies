"""Integer and rational checks for the two-sided kernel and slots at seven."""
from collections import Counter
from fractions import Fraction as Q
from math import comb, factorial, prod


def plus(b, j, x):
    b[j] += x


def split(n):
    # Ordered split histories aggregated by the remaining marked length k
    # and the sorted lengths of unmarked points. No closed formula assumed.
    from collections import defaultdict
    a = {(n, ()): Q(1)}
    c = []
    while a:
        m = sum(-k*value**2
                * prod(Q(factorial(count), j**count)
                       for j, count in Counter(P).items())
                for (k, P), value in a.items())
        c.append(m)
        b = defaultdict(Q)
        for (k, P), value in a.items():
            v = value / len(c)
            for i in range(1, k):
                plus(b, (k-i, tuple(sorted(P+(i,)))), -k*v)
            for t, j in enumerate(P):
                other = P[:t] + P[t+1:]
                for i in range(1, j):
                    word = tuple(sorted(other + (i, j-i)))
                    plus(b, (k, word), -j*v/2)
        a = b
    return c


def expected(n):
    # -binom(n+n^2 z,n-1)
    v = [Q(-1)]
    for i in range(n-1):
        z = [Q(0)]*(len(v)+1)
        for j, x in enumerate(v):
            z[j] += x*(n-i)/(i+1)
            z[j+1] += x*n*n/(i+1)
        v = z
    return v


def valuation(x, p):
    x = Q(x)
    assert x
    if x.denominator != 1:
        return valuation(x.numerator, p) - valuation(x.denominator, p)
    t = 0
    x = abs(x.numerator)
    while x % p == 0:
        t += 1
        x //= p
    return t


def pairings(vertices):
    if not vertices:
        yield ()
        return
    for i in range(1, len(vertices)):
        for tail in pairings(vertices[1:i]+vertices[i+1:]):
            yield ((vertices[0], vertices[i]),)+tail


def contractions():
    # Six labelled slots. Attach either four test slots or two test slots.
    lengths = [1, 1, 2, 2, 4, 4]
    forward = {}
    back = {}
    for J in pairings([2, 3, 4, 5]):
        forward[J] = Q(0)
    for W in pairings(list(range(6))):
        b = Q(1, prod(lengths[x]+lengths[y] for x, y in W))
        for J in forward:
            blocks = [{i} for i in range(6)]
            for x, y in W+J:
                a = next(t for t in blocks if x in t)
                c = next(t for t in blocks if y in t)
                if a != c:
                    a.update(c)
                    blocks.remove(c)
            forward[J] += b * 24**(len(blocks)-1)
        L = [edge for edge in W if min(edge) >= 2]
        if (0, 1) in W:
            b *= 24
        else:
            L.append(tuple(sorted([j for i, j in W if i < 2])))
        J = tuple(sorted(L))
        back[J] = back.get(J, Q(0)) + b
    return list(forward.values()), [back[J] for J in forward]


def main():
    for n in range(2, 17):
        assert split(n) == expected(n)
    print("Split polynomials verified for 2 <= n <= 16")
    for p in [3, 5, 7, 11, 13]:
        z = Q(1, 1-p)
        u = sum(x*z**i for i, x in enumerate(split(p)))
        assert valuation(u, p) == 1
        print("odd prime", p, "readout", u)
    for d, n, e in [(0, 8, 3), (1, 3, 0), (2, 2, 1), (3, 3, 1),
                   (4, 4, 2), (5, 5, 0), (6, 6, 2), (7, 7, 2)]:
        for t in ([int(d != 1)] if d % 2 else range(1, 65, 2)):
            assert valuation(comb(n+n*n*t*t, n-1), 2) == e
    print("Eight rows at 2 verified on the indicated residues")
    assert valuation(3*26*28, 7) == 1
    u, v = contractions()
    assert u == [Q(2453, 225), Q(17761, 1800), Q(17761, 1800)]
    assert v == [Q(761, 1800), Q(17, 45), Q(17, 45)]
    print("Six-to-two and six-to-four")
    for row in (u, v):
        print(row, [x.numerator*pow(x.denominator, -1, 7) % 7 for x in row])


if __name__ == "__main__":
    main()
