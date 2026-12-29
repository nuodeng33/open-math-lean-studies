"""A finite certificate for the eleven-position problem. Python 3, standard library."""
from itertools import combinations, permutations, product
from math import comb
from collections import Counter

if not __debug__:
    raise SystemExit("Assertions are required.")

V = range(6)
DIRECTIONS = tuple(permutations(V, 2))
PLACES = tuple((i, j) for i in V for j in V if i <= j)
INDEX = {p: i for i, p in enumerate(PLACES)}
MASK = tuple(tuple(1 << INDEX[tuple(sorted((p[i], p[j])))] for i, j in PLACES)
             for p in permutations(V))
ROWS = """
11 22 33 44 55 01 02 03 14 25 45
22 33 44 55 01 02 03 04 12 13 15
22 33 44 55 01 02 03 04 12 15 35
22 33 44 55 01 02 03 12 14 35 45
22 33 44 55 01 02 03 14 15 24 35
33 44 55 01 02 03 04 12 13 14 25
33 44 55 01 02 03 04 12 13 15 24
33 44 55 01 02 03 04 12 13 25 45
22 44 55 01 02 03 12 13 24 35 45
33 44 55 01 02 03 12 14 25 34 35
44 55 01 02 03 04 12 13 14 23 25
44 55 01 02 03 04 12 13 15 23 45
"""


def orbit(I):
    return {sum(row[i] for i in I) for row in MASK}


def pair(i, j):
    return (min(i, j), max(i, j))


def hall(S):
    # Each missing position contributes three identical neighbour sets.
    unions = [0]
    for i, j in PLACES:
        if (i, j) in S:
            continue
        m = sum(1 << k for k, (a, b) in enumerate(DIRECTIONS)
                if (b == i and pair(a, j) in S) or (b == j and pair(i, a) in S))
        n = len(unions)
        for t in range(n):
            v = unions[t] | m
            if v.bit_count() < 3 * (1 + t.bit_count()):
                return False
            unions.append(v)
    assert len(unions) == 1024
    return True


def all_orbits():
    seen = bytearray(1 << 21)
    good = set()
    count = 0
    sizes = Counter()
    for I in combinations(range(21), 11):
        bit = sum(1 << i for i in I)
        if seen[bit]:
            continue
        O = orbit(I)
        for q in O:
            assert not seen[q]
            seen[q] = 1
        count += 1
        S = {PLACES[i] for i in I}
        if hall(S):
            good.add(min(O))
            sizes[len(O)] += 1
    assert sum(seen) == comb(21, 11)
    print("orbits", count, "support masks", sum(seen))
    print("Hall orbits by size", sorted(sizes.items()))
    print("labelled successes", sum(k * v for k, v in sizes.items()))
    return good


def determinant(rows):
    # Exact fraction-free elimination with row swaps.
    a = [list(row) for row in rows]
    n = len(a)
    assert all(len(row) == n for row in a)
    sign = prev = 1
    for j in range(n - 1):
        h = next((i for i in range(j, n) if a[i][j]), None)
        if h is None:
            return 0
        if h != j:
            sign = -sign
            a[j], a[h] = a[h], a[j]
        z = a[j][j]
        for i in range(j+1, n):
            for k in range(j+1, n):
                v = z * a[i][k] - a[i][j] * a[j][k]
                a[i][k], rem = divmod(v, prev)
                assert not rem
        prev = z
    return sign * a[-1][-1]


def congruence(A):
    def b(x, y, c):
        return A.get(pair(x, y), (0, 0, 0))[c]
    return [[(b(a, j, c) if b0 == i else 0) + (b(i, a, c) if b0 == j else 0)
             for a, b0 in DIRECTIONS] for i, j in PLACES if (i, j) not in A for c in range(3)]


def sextic(A):
    # Straight coefficient expansion of the determinant and its differential.
    basis = [(i, j, 6-i-j) for i in range(7) for j in range(7-i)]
    rows = [[0]*33 for _ in basis]
    ids = {s: i for i, s in enumerate(A)}
    for p in permutations(V):
        s = [pair(i, p[i]) for i in V]
        if any(x not in ids for x in s):
            continue
        sign = (-1)**sum(p[i] > p[j] for i, j in combinations(V, 2))
        for t in product(range(3), repeat=6):
            row = rows[basis.index(tuple(t.count(j) for j in range(3)))]
            vals = [A[x][j] for x, j in zip(s, t)]
            for i in V:
                v = sign
                for j in V:
                    if j != i:
                        v *= vals[j]
                row[ids[s[i]]*3+t[i]] += v
    return rows


def pivot_minor(rows):
    # Candidate indices modulo 1009, followed by an integer determinant.
    work, cols = {}, []
    for j, v in enumerate(zip(*rows)):
        v = [x % 1009 for x in v]
        for i in range(len(rows)):
            if not v[i]:
                continue
            if i not in work:
                a = pow(v[i], -1, 1009)
                work[i] = [x*a % 1009 for x in v]
                cols.append(j)
                break
            v = [(x - v[i]*y) % 1009 for x, y in zip(v, work[i])]
    assert len(cols) == len(rows)
    minor = determinant([[row[j] for j in cols] for row in rows])
    assert minor != 0
    return minor, cols


def nodal(S, n):
    z0 = [
        (6,-8,1,-4,-7,-5), (0,-8,1,-5,-6,1), (5,-11,1,-7,-1,-4),
        (9,-8,-4,-7,2,-8), (6,-11,-1,-4,2,-8), (3,-8,-5,0,-4,-2),
        (3,-11,-2,0,-4,-2), (8,-11,-7,2,-1,-7), (-11,-4,-7,-5,6,-1),
        (-17,-1,-4,-5,-5,10), (-17,-5,-4,-13,-1,18), (-18,-4,-4,-8,-1,13)
    ]
    x = [0,-5,2,6,5,5,-6,-3,-6,0,5]
    y = [0,0,0,3,-1,5,-4,-6,0,-7,7]
    z = z0[n-1]+(6,-1,-1,2,5)
    for L in (x, y):
        L[0] = -sum((1+(i!=j))*L[k] for k,(i,j) in enumerate(S))
    return dict(zip(S,zip(x,y,z)))


def basis(d):
    return [(i,j,d-i-j) for i in range(d+1) for j in range(d+1-i)]


def check_node(A, rows):
    C = [[A.get(pair(i,j), (0,0,0))[2] for j in V] for i in V]
    assert all(sum(row) == 0 for row in C)
    assert determinant([r[:-1] for r in C[:-1]]) != 0
    for i in (0,1):
        assert sum((1+(a!=b))*v[i] for (a,b),v in A.items()) == 0
    # Euler's identity in the 33 entries recovers the sextic itself.
    flat = [x for tr in A.values() for x in tr]
    f = {}
    for ix,row in zip(basis(6), rows):
        value, rem = divmod(sum(x*y for x,y in zip(row,flat)),6)
        assert not rem
        f[ix] = value
    assert f[0,0,6]==f[1,0,5]==f[0,1,5]==0
    assert f[1,1,4]**2 != 4*f[2,0,4]*f[0,2,4]
    # All degree 13 forms vanishing at this point lie in the Jacobian ideal.
    ids = {s:i for i,s in enumerate(basis(13)[1:])}
    matrix = [[0]*135 for _ in ids]
    for d in range(3):
        for j,m in enumerate(basis(8)):
            for a,v in f.items():
                if v and a[d]:
                    b = tuple(a[i]+m[i]-(i==d) for i in range(3))
                    matrix[ids[b]][d*45+j] += a[d]*v
    u, _ = pivot_minor(matrix)
    return u


if __name__ == "__main__":
    good = all_orbits()
    for n, line in enumerate(ROWS.strip().splitlines(), 1):
        S = [tuple(map(int, s)) for s in line.split()]
        assert len(set(S)) == 11 and hall(S)
        good.remove(min(orbit(tuple(INDEX[x] for x in S))))
        A = nodal(S, n)
        u = determinant(congruence(A))
        assert u
        J = sextic(A)
        v, cols = pivot_minor(J)
        w = check_node(A,J)
        print(n, len(orbit(tuple(INDEX[x] for x in S))), u, v % 1009, w % 1009)
    assert not good
    print("PASS")
