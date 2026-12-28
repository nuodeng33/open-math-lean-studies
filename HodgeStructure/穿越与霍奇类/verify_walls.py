"""Integer realization of the oriented walls of Sec. 10.6, second example.

Run python -B verify_walls.py [original-directory] [--show]
The directory must contain marks.py and chambers.json. Without a directory
argument we look next to this script, then in the sibling volume.
For a self-contained integer fan check use --integer-only.

This certificate uses no optimizer, floating point, NumPy or external package.
The row labels are fixed. It checks all 35 choose 3 signs AND reconstructs the
signed vertices, open arcs and chambers. No projective equivalence is claimed.
"""
import argparse
from collections import Counter
from itertools import combinations
from math import gcd
from pathlib import Path
import json
import sys


HERE = Path(__file__).resolve().parent
T = list(combinations(range(7), 3))
LABELS = ["".join(str(x+1) for x in t) for t in T]


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def cross(a, b):
    return tuple(a[i]*b[j] - a[j]*b[i] for i, j in ((1, 2), (2, 0), (0, 1)))


def sign(x):
    return (x > 0) - (x < 0)


def normal(rows, triple, interval=False):
    """Positive rescaling of the third residual after eliminating columns 1,2."""
    a, b, *tail = zip(*(rows[i] for i in triple))
    z = cross(a, b)
    orient = z[2].sign() if interval else sign(z[2])
    assert orient != 0
    n = [dot(z, c)*orient for c in tail]
    if interval:
        return n
    divisor = gcd(*n)
    assert divisor > 0
    return [x//divisor for x in n]


def chirotope(normals, original=None):
    counts = Counter()
    for i, j in combinations(range(35), 2):
        ray = cross(normals[i], normals[j])
        assert any(ray), (i, j)
        if original is not None:
            ref_ray = cross(original[i], original[j])
        for k in range(j+1, 35):
            d = dot(ray, normals[k])
            counts[sign(d)] += 1
            # Four marks give a zero determinant identically. Elimination
            # places the three row relations inside a space of dimension two.
            if len(set(T[i]+T[j]+T[k])) == 4:
                assert d == 0, (i, j, k)
            else:
                assert d != 0, (i, j, k)
                if original is not None:
                    ref = dot(ref_ray, original[k])
                    assert sign(d) == ref.sign(), (i, j, k)
    assert counts[0] == 140 and counts[-1] + counts[1] == 6405
    print("35 choose 3 determinants (negative, zero, positive):",
          counts[-1], counts[0], counts[1])


def reconstruct(normals):
    """At each vertex, signs on an open arc are the first nonzero signs
    along v + eps*tangent. A second, smaller step gives the two neighbors.
    The ray and all tests have integer coordinates.
    """
    vertices = {}
    incidence = Counter()
    chambers = set()
    for i, j in combinations(range(35), 2):
        ray = cross(normals[i], normals[j])
        for v in (ray, tuple(-x for x in ray)):
            vals = [dot(v, w) for w in normals]
            zeros = [k for k, d in enumerate(vals) if not d]
            assert len(zeros) in (2, 4)
            # A vertex on four circles occurs in six pairwise computations.
            if zeros[:2] != [i, j]:
                continue
            bits = sum(1 << k for k, d in enumerate(vals) if d > 0)
            mask = sum(1 << k for k in zeros)
            assert (bits, mask) not in vertices
            star = set()
            for k in zeros:
                tangent = cross(normals[k], v)
                slopes = {j0: dot(tangent, normals[j0]) for j0 in zeros if j0 != k}
                assert all(slopes.values())
                for direction in (-1, 1):
                    b = bits | sum(1 << h for h, d in slopes.items() if d*direction > 0)
                    incidence[b, 1 << k] += 1
                    star.update((b, b | (1 << k)))
            assert len(star) == 2*len(zeros)
            vertices[bits, mask] = sorted(star)
            chambers.update(star)
    assert set(incidence.values()) == {2}
    assert (len(vertices), len(incidence), len(chambers)) == (840, 1820, 982)
    assert sum(z.bit_count() == 4 for _, z in vertices) == 70
    print("Signed vertices, arcs, chambers:", len(vertices), len(incidence), len(chambers))
    return vertices, set(incidence), chambers


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original", type=Path, nargs="?")
    parser.add_argument("--show", action="store_true")
    parser.add_argument("--integer-only", action="store_true")
    args = parser.parse_args()
    table = json.loads((HERE / "integer_walls.json").read_text(encoding="utf-8"))
    rows = table["rows"]
    assert len(rows) == 7 and all(len(row) == 5 for row in rows)
    assert all(type(v) is int for row in rows for v in row)
    normals = [normal(rows, t) for t in T]
    assert LABELS == table["triples"] and normals == table["normals"]
    print("Max |row coordinate|, max |normal coordinate|:",
          max(abs(x) for r in rows for x in r), max(abs(x) for n in normals for x in n))
    if args.show:
        for label, n in zip(LABELS, normals):
            print(label, *n)
    if args.integer_only:
        chirotope(normals)
        reconstruct(normals)
        print("PASS: integer data only. Original data were not used.")
        return
    root = args.original
    if root is None:
        root = HERE if (HERE / "marks.py").is_file() else (
            HERE.parent / "结构竞态与霍奇几何")
    sys.path.insert(0, str(root.resolve()))
    import marks
    assert Path(marks.__file__).resolve() == (root / "marks.py").resolve()
    # Recompute exact derivatives independently of all cached signs. The
    # fixed-point boxes use outward rounding. sign() fails on any zero overlap.
    polys = marks.normals()
    original_rows = [[g(t)*marks.A(t).sign() for g in polys] for t in marks.roots()]
    for k in (2, 5):
        for indices in combinations(range(7), k):
            d = marks.determinant([rows[i][:k] for i in indices])
            ref = marks.determinant([original_rows[i][:k] for i in indices])
            assert sign(d) == ref.sign()
    original = [normal(original_rows, t, interval=True) for t in T]
    chirotope(normals, original)
    vertices, arcs, chambers = reconstruct(normals)
    data = json.loads((root / "chambers.json").read_text(encoding="utf-8"))
    assert data["triples"] == LABELS
    assert len(data["vertices"]) == len(vertices)
    assert {(b, z): star for b, z, star in data["vertices"]} == vertices
    assert len(data["edges"]) == len(arcs)
    assert {tuple(edge) for edge in data["edges"]} == arcs
    assert {u for b, z in data["edges"] for u in (b, b | z)} == chambers
    print("PASS: all signs, dependencies, labelled vertices, stars, arcs and chambers agree.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    main()
