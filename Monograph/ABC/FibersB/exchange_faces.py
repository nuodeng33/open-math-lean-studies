"""Cross-check the four mixed volumes of ExchangeB by face pyramids.

Run with Python 3.10+ and python-flint. Input supports and candidate normals
come from the adjacent ExchangeB package. This script does not import the
lattice enumerator, a polyhedral library or a mixed-volume solver.
"""
from collections import Counter
from functools import lru_cache
import json
import math
from pathlib import Path
import sys

from flint import fmpz_mat

EXCHANGE = Path(__file__).resolve().parent.parent / "ExchangeB"
if __name__ == "__main__" and len(sys.argv) > 1:
    EXCHANGE = Path(sys.argv[1]).resolve(strict=True)
sys.path.insert(0, str(EXCHANGE))
from fixed_model import supports


def bits(mask):
    """Indices of the points selected in one summand."""
    while mask:
        lowest = mask & -mask
        yield lowest.bit_length() - 1
        mask ^= lowest


def subtract(a, b):
    return tuple(x-y for x, y in zip(a, b, strict=True))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def span(rows):
    """Exact echelon reduction. Return pivot coordinates and a row basis."""
    pivots = {}
    for r in rows:
        assert len(r) == 6
        row = list(r)
        for i in range(6):
            a = row[i]
            if not a:
                continue
            if i in pivots:
                q = pivots[i]
                row = [x*q[i]-a*y for x, y in zip(row, q, strict=True)]
            else:
                g = math.gcd(*row)
                pivots[i] = tuple(x//g for x in row)
                break
    keys = tuple(sorted(pivots))
    return keys, tuple(pivots[k] for k in keys)


def check_family(family, normals):
    """Compute the squarefree coefficient of normalized six-volume."""
    F = [sorted(s) for s in family]
    assert len(F) == 6 and all(F)
    assert all(len(u) == 6 and all(type(x) is int for x in u) for s in F for u in s)
    top = tuple((1 << len(s))-1 for s in F)
    candidates = set()
    for v in normals:
        assert len(v) == 6 and all(type(x) is int for x in v)
        face = []
        for p in F:
            scores = [dot(u, v) for u in p]
            maximum = max(scores)
            face.append(sum(1 << i for i, score in enumerate(scores) if score == maximum))
        candidates.add(tuple(face))

    @lru_cache(None)
    def summand(i, mask):
        a = F[i][next(bits(mask))]
        return a, span(subtract(F[i][k], a) for k in bits(mask))[1]

    @lru_cache(None)
    def projection(face):
        rows = []
        for i, mask in enumerate(face):
            rows.extend(summand(i, mask)[1])
        ids, basis = span(rows)
        # Absolute determinant in the face's own pivot projection.
        denominator = abs(math.prod(row[i] for row, i in zip(basis, ids, strict=True)))
        assert denominator > 0
        return ids, basis, denominator

    facets = sorted(z for z in candidates if len(projection(z)[0]) == 5)
    assert len(projection(top)[0]) == 6
    counts = Counter()

    def children(face, d):
        # The intersection of exposed faces of the sum is nonempty
        # exactly when each summand intersection is nonempty.
        pieces = set()
        for outer in facets:
            cut = tuple(a & b for a, b in zip(face, outer, strict=True))
            if cut != face and all(cut):
                pieces.add(cut)
        result = []
        for cut in sorted(pieces, key=lambda z: (-sum(x.bit_count() for x in z), z)):
            if any(all(x & y == x for x, y in zip(cut, h, strict=True)) for h in result):
                continue
            if len(projection(cut)[0]) == d-1:
                result.append(cut)
        return result

    @lru_cache(None)
    def expand(face):
        ids = projection(face)[0]
        d = len(ids)
        counts[d] += 1
        if d == 0:
            assert all(x.bit_count() == 1 for x in face)
            return frozenset(), {0:1}, tuple(summand(i,m)[0] for i,m in enumerate(face))
        subs = children(face, d)
        assert len(subs) >= d+1
        if d == 1:
            assert len(subs) == 2
        edges = Counter()
        volume = Counter()
        apex = None
        for h in subs:
            ridges, area, q = expand(h)
            edges.update(ridges)
            if apex is None:
                apex = q
                continue
            if q == apex:
                continue
            _, basis, denominator = projection(h)

            def cofactor(j):
                if d == 1:
                    return 1
                minor = [[row[i] for i in ids if i != ids[j]] for row in basis]
                return (-1)**(d-1-j) * int(fmpz_mat(minor).det())

            cofs = [cofactor(j) for j in range(d)]
            height = [sum((a[i]-b[i])*c for i,c in zip(ids,cofs,strict=True))
                      for a,b in zip(apex,q,strict=True)]
            assert all(v >= 0 for v in height) or all(v <= 0 for v in height)
            # Work modulo t_i^2, so a squarefree monomial is just a bit mask.
            new = Counter()
            for i, v in enumerate(height):
                if not v:
                    continue
                for mask, val in area.items():
                    if not mask & (1 << i):
                        new[mask | (1 << i)] += abs(v)*val
            for mask, val in new.items():
                assert mask.bit_count() == d
                quotient, remainder = divmod(val, denominator)
                assert remainder == 0
                volume[mask] += quotient
        # Each ridge is incident with both adjacent facets. By induction and
        # connectedness of the facet adjacency graph this proves completeness.
        assert all(n == 2 for n in edges.values())
        return frozenset(subs), dict(volume), apex

    _, volume, _ = expand(top)
    value, remainder = divmod(volume.get(63,0), math.factorial(6))
    assert remainder == 0
    return value, tuple(counts[j] for j in range(7))


def main():
    if not __debug__:
        raise RuntimeError("This check requires assertions.")
    normals = json.loads((EXCHANGE / "fixed_normals.json").read_text(encoding="ascii"))
    out = {}
    for tag, family in supports():
        result, counts = check_family(family, normals[tag])
        out[tag] = result
        print(tag, "faces by dimension", counts, "mixed volume", result, flush=True)
    assert out == {"x":924, "s0":1176, "s1":1086, "s2":1140}
    assert out["x"]-3 == 921 and out["s1"]+out["s2"]-out["s0"] == 1050


if __name__ == "__main__":
    main()
