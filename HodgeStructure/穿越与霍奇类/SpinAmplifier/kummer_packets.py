"""Rank-two Kummer packets with one fixed six-dimensional marking.
All operations are signed integers or bitwise operations on exterior powers over F2.
"""
from collections import Counter
from itertools import combinations

if not __debug__:
    raise RuntimeError("Run without -O.")

points = tuple(range(16))
pairs = tuple(combinations(range(4), 2))
unit = tuple(1 << j for j in range(6))
chars = [sum(((x & y).bit_count() % 2) << x for x in points) for y in points]
affine = frozenset(chars + [65535 ^ w for w in chars])


def q(v):
    return sum(((v >> i) & (v >> (5-i)) & 1) for i in range(3)) % 2


def polar(v, u):
    return q(v) ^ q(u) ^ q(v ^ u)


def tr(v, u):
    return u ^ (v if polar(v, u) else 0)


def f(v, x):
    return sum(((v >> j) & (x >> a) & (x >> b) & 1)
               for j, (a, b) in enumerate(pairs)) % 2


words = [sum(f(v, x) << x for x in points) for v in range(64)]
quad = {word ^ l: u for u, word in enumerate(words) for l in affine}
assert len(quad) == 2048
assert all(q(v) == ((v & 1)*((v >> 5) & 1) ^
                    ((v >> 1) & 1)*((v >> 4) & 1) ^
                    ((v >> 2) & 1)*((v >> 3) & 1)) for v in range(64))
anisotropic = [v for v in range(64) if q(v)]
assert len(anisotropic) == 28
v0 = 33    # e_1 wedge e_2 + e_3 wedge e_4
assert (words[v0].bit_count(), q(v0)) == (6, 1)


def linear_maps(cols=(0,), d=0):
    if d == 4:
        yield cols
        return
    for y in range(1, 16):
        if y not in cols:
            yield from linear_maps(cols + tuple(v ^ y for v in cols), d+1)


def packet():
    goals = {tuple(tr(v0, tr(v, u)) for u in unit): v for v in anisotropic}
    assert len(goals) == 28
    found = {}
    total = 0
    for A in linear_maps():
        total += 1
        image = tuple(quad[chars[A[1 << i]] & chars[A[1 << j]]] for i, j in pairs)
        # The generated A gives rows. Convert to a map on points.
        if image in goals:
            v = goals[image]
            assert v not in found
            found[v] = tuple(sum(((A[1 << j] & x).bit_count() % 2) << j
                                 for j in range(4)) for x in points)
        assert image != tuple(tr(v0, u) for u in unit)
    assert total == 20160 and len(found) == 28
    return found

def shifted(w, point):
    return sum(((w >> (i ^ point)) & 1) << i for i in points)


def masks(A):
    return [sum(1 << (16*i+(A[i] ^ t)) for i in points) for t in points]


def lift(v, A):
    w = words[v]
    assert {(w ^ a).bit_count() for a in affine} == {6, 10}
    if w.bit_count() == 10:
        w ^= 65535
    signed = [shifted(w, x) for x in points]
    assert all((a ^ b).bit_count() == 8 for a, b in combinations(signed, 2))

    def transform(w0):
        return sum(((w0 >> A[x]) & 1) << x for x in points)

    for u in range(64):
        assert quad[transform(words[u])] == tr(v0, tr(v, u))
        assert (words[u] & w).bit_count() % 2 == polar(u, v)

    # Glue action of convolution by (-1)^Q / 4.
    def image(f, multiplier):
        a = f.bit_count()
        def partial(x):
            return multiplier*(a-2*(f & signed[x]).bit_count())
        d = [partial(x) for x in points]
        if d[0] % 4:
            # Add two times the indicator of the origin to enter the kernel.
            d = [n+2-4*(sg & 1) for n, sg in zip(d, signed)]
        assert all(x % 4 == 0 for x in d)
        return sum(((x//4) % 2) << i for i, x in enumerate(d))

    for u in range(64):
        assert quad[image(words[u], 1)] == tr(v, u)
    for f in affine:
        assert image(f, 1) in affine
    for i in points:
        assert image(1 << i, 2) in affine
    return [sum(signed[A[i] ^ t] << (16*i) for i in points) for t in points]


def check():
    linear = packet()
    perms, hads = [], []
    for v, A in linear.items():
        perms.extend(masks(A))
        hads.extend(lift(v, A))
    assert len(set(perms)) == len(set(hads)) == 448
    pp = Counter((a & b).bit_count() for a, b in combinations(perms, 2))
    hh = Counter(16-(a ^ b).bit_count()//8 for a, b in combinations(hads, 2))
    ph = Counter(4-(a & b).bit_count()//2 for a in perms for b in hads)
    assert all((a ^ b).bit_count() % 8 == 0 for a, b in combinations(hads, 2))
    assert all((a & b).bit_count() % 2 == 0 for a in perms for b in hads)
    assert pp == hh == {0: 43680, 1: 43008, 4: 13440}
    assert ph == {1: 86016, 0: 80640, 4: 31360, -4: 2688}
    totals = {6+t: m for t, m in (pp+hh+ph).items()}
    assert totals == {2: 2688, 6: 168000, 7: 172032, 10: 58240}
    assert sum(totals.values()) == 896*895//2
    print("PASS. 28 forms, 20160 matrices, 448 permutations, 448 Hadamards.")
    print("Relative traces on H^2:", sorted(totals.items()))


if __name__ == "__main__":
    check()
