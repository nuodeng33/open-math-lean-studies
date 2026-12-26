#!/usr/bin/env python3
"""Stream the concise complex-border-rank witness as sparse rational entries.

Each output line is a JSON array [i,j,k,numerator,denominator] with i <= j <= k.
Indices start at zero. Fill the other permutations by symmetry and all absent
triples by zero. Run with --output NAME.jsonl.gz for compressed output.
This independent arithmetic expansion is a convenience for readers. The Lean
result uses the defining cochains, with no input from the expansion.
"""

import argparse
import gzip
import hashlib
import itertools
import json
import math
import sys
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

BASE = Path(__file__).resolve().parent
CERT = BASE.parent / "Certificate"


def require(test, what):
    if not test:
        raise ValueError(what)


def restriction(faces, size):
    pending = set(range(size)) - {12, 13, 18}
    selected = [size + t for t in range(len(faces))]
    while pending:
        before = len(pending)
        for t, face in enumerate(faces):
            remaining = pending.intersection(face)
            if len(remaining) == 1:
                u = remaining.pop()
                pending.remove(u)
                selected[t] = u
        require(len(pending) < before, "incomplete pivot plan")
    return selected


def cofactor(face, omitted):
    a, b, c = [v for j, v in enumerate(face) if j != omitted]
    return (-1)**omitted * (a*b*b + b*c*c + c*a*a - a*c*c - c*b*b - b*a*a)


def nonzero(row):
    return {i: v for i, v in row.items() if v}


def project(face, p, edges):
    # Linear and twice-quadratic jets. The Lagrange weights at the three
    # consecutive sites of a colour are integers, even outside that block.
    a, w = defaultdict(int), defaultdict(int)
    for vertex in face:
        data = edges.get((face[0], vertex))
        if data is None:
            continue
        s = sum(data[:4])
        for r in range(4):
            h, t = data[r], s * data[r] - data[4+r]
            if h == t == 0:
                continue
            v = vertex - 3*r
            lag = ((v-1)*(v-2)//2, v*(2-v), v*(v-1)//2)
            a[vertex] += h * p[vertex]
            w[vertex] += t * p[vertex]
            for j, coeff in enumerate(lag):
                a[3*r+j] -= coeff * h * p[vertex]
                w[3*r+j] -= coeff * t * p[vertex]
    return nonzero(a), nonzero(w)


def stabilizer(i, j, k):
    return 6 if i == k else (2 if i == j or j == k else 1)


def expand(frame, rows, size):
    edges = {}
    for i, j, *data in frame["edges"]:
        require(len(data) == 8 and (i, j) not in edges, "edge table")
        edges[i, j] = data
        edges[j, i] = [-v for v in data]
    by_index = {i: t for t, i in enumerate(rows)}
    require(len(by_index) == len(rows), "repeated row")
    tensor = defaultdict(Fraction)
    for t, face in enumerate(frame["faces"]):
        p = {v: cofactor(face, j) for j, v in enumerate(face)}
        require(len(p) == 4 and all(p.values()), "face degeneracy")
        den = 4 * math.prod(p.values())
        a, w = project(face, p, edges)

        def compress(array):
            return {by_index[v]: x for v, x in array.items() if v in by_index}

        p, a, w = map(compress, (p, a, w))
        if rows[t] == size + t:
            for i, j in itertools.combinations_with_replacement(p, 2):
                tensor[tuple(sorted((i, j, t)))] += p[i] * p[j]
        if not a:
            continue
        numerators = defaultdict(int)
        for i, j, k in itertools.combinations_with_replacement(sorted(a), 3):
            numerators[i, j, k] = 4 * a[i] * a[j] * a[k]
        for i, j, k in itertools.product(p, a, w):
            key = tuple(sorted((i, j, k)))
            numerators[key] -= stabilizer(*key) * p[i] * a[j] * w[k]
        for key, num in numerators.items():
            if num:
                tensor[key] += Fraction(num, den)
    return nonzero(tensor)


def compare(frame, rows, tensor, size):
    sys.path.insert(0, str(CERT))
    import coordinates

    require(rows == coordinates.rows(frame["faces"]), "row plan mismatch")
    keys = sorted(tensor)
    checks = {keys[j * (len(keys)-1) // 30] for j in range(31)}
    checks.update([(1, 77, 156), (19, 77, 156), (0, 77, 156), (0, 0, 0)])
    checks.update((i, i, i) for i in range(0, len(rows), 1024))
    checks.add(next(key for key in keys if stabilizer(*key) == 2 and
                    any(rows[i] >= size for i in key)))
    for key in sorted(checks):
        actual = coordinates.value(frame, key)
        require(actual == tensor.get(key, 0), f"inconsistent entry at {key}")
    return len(checks)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="new .jsonl.gz file for the sparse entries")
    args = parser.parse_args()
    frame = json.loads((CERT / "frame.json").read_text(encoding="utf-8"))
    size = len(frame["near"])
    require(size == 1428 and len(frame["faces"]) == 9215, "unexpected size")
    rows = restriction(frame["faces"], size)
    tensor = expand(frame, rows, size)
    check_count = compare(frame, rows, tensor, size)
    full = sum(6 // stabilizer(*key) for key in tensor)
    digest = hashlib.sha256()
    stream = None
    if args.output:
        if not args.output.name.endswith(".jsonl.gz"):
            parser.error("Choose a filename ending in .jsonl.gz")
        stream = gzip.GzipFile(filename=str(args.output), mode="xb", mtime=0)
    try:
        for key, value in sorted(tensor.items()):
            row = [*key, value.numerator, value.denominator]
            data = (json.dumps(row, separators=(",", ":")) + "\n").encode("ascii")
            digest.update(data)
            if stream:
                stream.write(data)
    finally:
        if stream:
            stream.close()
    print("Dimension", len(rows))
    print("Nonzero sorted triples", len(tensor))
    print("Nonzero ordered entries", full)
    print("Exact entry checks", check_count)
    print("SHA-256 of uncompressed JSON Lines", digest.hexdigest())


if __name__ == "__main__":
    main()
