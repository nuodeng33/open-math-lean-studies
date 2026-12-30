"""Finite arithmetic checks for DicksonSupport. Pure Python, no imported CAS."""

from itertools import product
from math import gcd


def bit_values(bits, labels):
    return tuple((-1)**(bin(bits & v).count("1") % 2) for v in labels)


def odd_tests():
    families, low, deficient = 0, 0, 0
    for subset in range(256):
        labels = [v for v in range(8) if subset & (1 << v)]
        image = {bit_values(b, labels) for b in range(8)}
        closure = image | {tuple(-x for x in word) for word in image}
        g = 99
        for c in range(1, 1 << len(labels)):
            wt = bin(c).count("1")
            v = 0
            for i, label in enumerate(labels):
                if c & (1 << i):
                    v ^= label
            if not v and wt % 2 == 0:
                g = min(g, wt)
        assert (len(closure) == (1 << len(labels))) == (g == 99)
        for coeff in product((-1, 0, 1), repeat=len(labels)):
            size = sum(map(abs, coeff))
            level = max(abs(sum(x*y for x, y in zip(coeff, w))) for w in image)
            if size < g:
                assert size == level
                low += 1
            if size > level:
                deficient += 1
        families += 1
    assert {bit_values(b, (1, 2, 3)) for b in range(4)} == {
        w for w in product((-1, 1), repeat=3) if w[0]*w[1]*w[2] == 1}
    assert {abs(a+b+c-d) for a, b, c, d in
            (bit_values(x, (1, 2, 4, 7)) for x in range(8))} == {2}
    print("Finite sign families", families, "short words", low, "strict defects", deficient)


def determinant_tests():
    units = {a for a in range(15) if gcd(a, 15) == 1}
    first = {a for a in units if sum((a*v) % 15 for v in (1, 4, -5)) == 15}
    second = {a for a in units if (5*a) % 15 == 5}
    assert first == {1, 2, 4, 8} == {pow(2, b, 15) for b in range(4)}
    assert second == {1, 4, 7, 13}
    for a in units:
        h = -1+sum((-a*v) % 15 for v in (1, 5, 5, 4))//15
        assert h == (a in first)+(a in second)
    for s, t in product((True, False), repeat=2):
        pair = {a for a in units if (a in first) == s and (a in second) == t}
        assert len(pair) == 2 and {(4*a) % 15 for a in pair} == pair
    assert 2**4+2**2-1 == 19 and 3**4+3**2-1 == 89
    print("15th-root indicators", sorted(first), sorted(second))


def matrix_tests():
    def mat(a, b):
        return tuple(tuple(sum(r[t]*c[t] for t in range(len(r)))
                           for c in zip(*b)) for r in a)

    def kron(a, b):
        return tuple(tuple(x*y for x in r for y in s) for r in a for s in b)

    def cc(x):
        a, b, c, d = x
        return ((0, 0, a, b), (0, 0, c, d), (-d, b, 0, 0), (c, -a, 0, 0))

    def sign(idxs):
        return tuple(tuple(idx*(i == j) for j in range(len(idxs)))
                     for i, idx in enumerate(idxs))

    eye = sign((1,)*4)
    parity = sign((1, 1, -1, -1))
    matrices = [kron(cc(x), eye) for x in eye] + [kron(parity, cc(x)) for x in eye]
    for i, a in enumerate(matrices):
        for j, b in enumerate(matrices):
            ab, ba = mat(a,b), mat(b,a)
            q = (-1 if i % 4 in (0, 3) else 1) if i ^ j == 3 else 0
            assert all(ab[k][l]+ba[k][l] == q*(k == l)
                       for k in range(16) for l in range(16))
    # Check the full 2^8 algebra by reducing all ordered products modulo 101.
    gens = [sign((1,)*16)]
    for a in matrices:
        gens += [mat(t, a) for t in gens]
    basis = {}
    for a in gens:
        row = [x % 101 for rr in a for x in rr]
        for i in range(256):
            if not row[i]:
                continue
            if i not in basis:
                inv = pow(row[i], -1, 101)
                basis[i] = [x*inv % 101 for x in row]
                break
            row = [(x-row[i]*y) % 101 for x, y in zip(row,basis[i])]
    assert len(basis) == 256
    assert 2*16+4*16+2*16 == 128 == 2**7
    print("Clifford relations", len(matrices)**2, "basis rank", len(basis))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    determinant_tests()
    matrix_tests()
    odd_tests()
