"""Exact independent verification of the four-dimensional constructions.

Run with plain Python 3 and its standard library. Each integer pair (a,b) denotes
a + b t for t = (sqrt(5) - 1)/2. No floating-point operations are used.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations

if not __debug__:
    raise RuntimeError("Run the certificate without -O so that all checks are enabled.")

O = (0, 0)
J = (1, 0)


def pair(x):
    return (x, 0) if isinstance(x, int) else x


def mul(x, y):
    """The relation t² = 1 - t reduces every product to an integer pair."""
    a, b = pair(x)
    c, d = pair(y)
    return a * c + b * d, a * d + b * c - b * d


def add(x, y):
    a, b = pair(x)
    c, d = pair(y)
    return a + c, b + d


def total(items):
    result = O
    for x in items:
        result = add(result, x)
    return result


def sign(x):
    """Compare (2a-b) + b sqrt(5) with zero by squaring opposite signs."""
    a, b = pair(x)
    u = 2 * a - b
    if u >= 0 and b >= 0:
        return int(u != 0 or b != 0)
    if u <= 0 and b <= 0:
        return -1
    assert u * u != 5 * b * b
    return (1 if u > 0 else -1) * (1 if u * u > 5 * b * b else -1)


def dot(x, y):
    assert len(x) == len(y)
    return total(mul(a, b) for a, b in zip(x, y))


def validate(L, points, facets, polygons, expected, verbose=True):
    """Reconstruct all facets, their intersections and the affine dimensions."""
    assert set(points) == set(L)
    v = {c: tuple(pair(x) for x in points[c]) for c in L}
    assert all(len(row) == 5 for row in v.values())
    # These two affine sections are both bounded. The second is used in Lean.
    for section in ([10, 10, 10, 1, 1], [(1, 1)] * 3 + [1, 1]):
        assert all(sign(dot(row, section)) > 0 for row in v.values())

    @lru_cache(None)
    def minor(labels, cols):
        if not labels:
            return J
        return total(
            mul((-1) ** j, mul(v[labels[0]][c], minor(labels[1:], cols[:j] + cols[j + 1:])))
            for j, c in enumerate(cols)
        )

    cols = tuple(range(5))
    assert minor("DEZUV", cols) != O

    # Every facet of a full-dimensional cone in dimension five contains
    # four linearly independent generators. Test all four-element subsets.
    forms = {}
    for subset in combinations(L, 4):
        normal = [mul((-1) ** j, minor(subset, cols[:j] + cols[j + 1:])) for j in cols]
        if not any(map(sign, normal)):
            continue
        signs = [sign(dot(normal, v[c])) for c in L]
        if min(signs) < 0:
            if max(signs) > 0:
                continue
            normal = [mul(-1, a) for a in normal]
        name = "".join(c for c, s in zip(L, signs) if s == 0)
        forms.setdefault(name, normal)

    assert len(forms) == len(facets)
    assert set(forms) == set(facets)
    for name, normal in forms.items():
        assert all(sign(dot(normal, v[c])) == int(c not in name) for c in L)

    # All nonempty faces, together with the empty face and the full polytope.
    faces = {frozenset(L)}
    for name in forms:
        faces.update([face.intersection(name) for face in faces])
    assert all(frozenset([c]) in faces for c in L)

    def dim(face):
        for r in range(min(len(face), 5), 0, -1):
            if any(minor(a, b) != O for a in combinations(face, r) for b in combinations(cols, r)):
                return r - 1
        return -1

    dimensions = {face: dim(face) for face in faces}
    for name in polygons:
        face = frozenset(name)
        assert dimensions[face] == 2
        assert sum(face.issubset(f) for f in forms) == 2
    counts = Counter(dimensions.values())
    assert counts[-1] == counts[4] == 1
    assert tuple(counts[i] for i in range(4)) == expected
    assert counts[0] - counts[1] + counts[2] - counts[3] == 0
    if verbose:
        print("Exact f-vector", tuple(counts[i] for i in range(4)))
        print(f"All {len(facets)} facet sets and seven distinguished polygonal faces verified.")
    return forms
