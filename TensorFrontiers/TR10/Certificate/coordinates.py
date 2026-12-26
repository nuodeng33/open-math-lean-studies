"""Integer construction of the coordinate map and exact access to the two cubics."""

import argparse
import json
from fractions import Fraction
from itertools import combinations, permutations
from math import prod
from pathlib import Path

SEED = (12, 13, 18)
N = 1428
M = 9215


def pivots(faces):
    """Each step replaces one auxiliary coordinate with a new vertex."""
    known = set(SEED)
    source = [0] * N
    slot = [0] * N
    level = [0] * N
    vertex = [SEED[0]] * M
    while len(known) < N:
        old = len(known)
        for t, face in enumerate(faces):
            unknown = set(face) - known
            if len(unknown) != 1:
                continue
            i = unknown.pop()
            source[i] = t
            slot[i] = face.index(i)
            level[i] = 1 + max(level[j] for j in face if j != i)
            vertex[t] = i
            known.add(i)
        if len(known) == old:
            raise ValueError("seed propagation stopped")
    return source, slot, level, vertex


def rows(faces):
    source, _, _, vertex = pivots(faces)
    return [
        i if source[i] == t and i not in SEED else N + t
        for t, i in enumerate(vertex)
    ]


def minor(triple):
    return prod(j - i for i, j in combinations(triple, 2))


def column(face):
    return {
        i: (-1) ** s * minor(face[:s] + face[s + 1 :])
        for s, i in enumerate(face)
    }


def lagrange(k, v):
    a = k // 3
    i, j = [t for t in range(3 * a, 3 * a + 3) if t != k]
    return (v - i) * (v - j) // ((k - i) * (k - j))


def value(frame, indices, ambient=False):
    """Indices are zero based. Return a Fraction without materializing a dense array."""
    faces = frame["faces"]
    limit = N + M if ambient else M
    if len(indices) != 3 or not all(0 <= i < limit for i in indices):
        raise ValueError(f"expected three indices in range({limit})")
    if not ambient:
        r = rows(faces)
        indices = [r[i] for i in indices]
    i, j, k = sorted(indices)
    if j >= N:
        return Fraction(0)
    if k >= N:
        p = column(faces[k - N])
        return Fraction(p.get(i, 0) * p.get(j, 0))
    edges = {}
    for start, end, *w in frame["edges"]:
        edges[start, end] = w
        edges[end, start] = [-v for v in w]
    result = Fraction(0)
    for face in faces:
        if any(v >= 12 and v not in face for v in indices):
            continue
        p = column(face)
        den = prod(p.values())
        a = dict.fromkeys(indices, 0)
        twice_b = dict.fromkeys(indices, 0)
        for v in face:
            edge = edges.get((face[0], v), [0] * 8)
            h = sum(edge[:4])
            for l in a:
                for color in range(4):
                    proj = int(l == v)
                    if l < 12 and l // 3 == color:
                        proj -= lagrange(l, v)
                    a[l] += proj * p[v] * edge[color]
                    twice_b[l] += proj * p[v] * (h * edge[color] - edge[4 + color])
        # The six permutations count multiplicity even for repeated indices.
        num = 4 * a[i] * a[j] * a[k] - sum(
            p.get(u, 0) * a[v] * twice_b[w] for u, v, w in permutations(indices)
        )
        result += Fraction(num, 4 * den)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("indices", type=int, nargs="*")
    parser.add_argument("--ambient", action="store_true")
    parser.add_argument("--rows", action="store_true", help="Print all selected ambient indices.")
    args = parser.parse_args()
    frame = json.loads(Path(__file__).with_name("frame.json").read_text(encoding="utf-8"))
    if args.rows:
        print(json.dumps(rows(frame["faces"])))
    elif args.indices:
        print(value(frame, args.indices, args.ambient))
    else:
        r = rows(frame["faces"])
        if len(set(r)) != M or {i for i in r if i < N} != set(range(N)) - set(SEED):
            raise ValueError("invalid coordinate selection")
        readouts = []
        for i, expected in enumerate((Fraction(27, 2), -33, 21)):
            triple = [r.index(j) for j in (i, 3, 6)]
            actual = value(frame, triple)
            if actual != expected:
                raise ValueError(f"wrong value at {triple}")
            readouts.append((triple, str(actual)))
        print("Concise coordinate count", len(r), "mixed entries", readouts)


if __name__ == "__main__":
    main()
