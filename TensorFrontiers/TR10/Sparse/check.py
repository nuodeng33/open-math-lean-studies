#!/usr/bin/env python3
"""Check the whole sparse array by expanding its diagonal cubic over Q."""

import gzip
import hashlib
import json
import math
import sys
from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path

BASE = Path(__file__).resolve().parent
CERT = BASE.parent / "Certificate"
sys.path.insert(0, str(CERT))
import coordinates as model


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def polynomial(frame):
    # The diagonal of the defining cubic is the sum of
    # c_F * (A_F^3 - 3 p_F A_F B_F) + 3 z_F p_F^2.
    # Variables outside the selected rows are set to zero.
    faces = frame["faces"]
    inverse = {v: i for i, v in enumerate(model.rows(faces))}
    edge = {}
    for u, v, *w in frame["edges"]:
        edge[u, v] = w
        edge[v, u] = [-x for x in w]
    poly = Counter()
    for t, face in enumerate(faces):
        p = model.column(face)
        denom = math.prod(p.values())
        a, w = {}, {}
        for i in set(face).union(range(12)):
            if i not in inverse:
                continue
            for v in face:
                row = edge.get((face[0], v), [0] * 8)
                for j in range(4):
                    proj = int(v == i)
                    if i < 12 and i // 3 == j:
                        proj -= model.lagrange(i, v)
                    if not proj:
                        continue
                    a[i] = a.get(i, 0) + proj * p[v] * row[j]
                    w[i] = w.get(i, 0) + proj * p[v] * (sum(row[:4]) * row[j] - row[4+j])
        a = {i: z for i, z in a.items() if z}
        w = {i: z for i, z in w.items() if z}
        p = {i: z for i, z in p.items() if i in inverse}
        aux = model.N + t
        if aux in inverse:
            for i, j in product(p, repeat=2):
                poly[tuple(sorted((i, j, aux)))] += 3 * p[i] * p[j]
        local = Counter()
        for i, j, k in product(a, repeat=3):
            local[tuple(sorted((i, j, k)))] += 2 * a[i] * a[j] * a[k]
        for i, j, k in product(p, a, w):
            local[tuple(sorted((i, j, k)))] -= 3 * p[i] * a[j] * w[k]
        for key, v in local.items():
            if v:
                poly[key] += Fraction(v, 2 * denom)
    return {tuple(sorted(inverse[i] for i in k)): v for k, v in poly.items() if v}


def main():
    frame = json.loads((CERT / "frame.json").read_text(encoding="utf-8"))
    poly = polynomial(frame)
    count = 0
    entries = 0
    digest = hashlib.sha256()
    last = (-1, -1, -1)
    with gzip.open(BASE / "tr10-9215.jsonl.gz", "rb") as source:
        for line in source:
            digest.update(line)
            row = json.loads(line)
            require(len(row) == 5 and all(type(x) is int for x in row), "invalid row")
            i, j, k, u, v = row
            key = (i, j, k)
            require(last < key and 0 <= i <= j <= k < model.M, "invalid index or order")
            require(u and v > 0 and math.gcd(u, v) == 1, "fraction")
            multiplicity = {1: 1, 2: 3, 3: 6}[len(set(key))]
            require(poly.pop(key, 0) == Fraction(multiplicity * u, v), f"mismatch at {key}")
            count += 1
            entries += multiplicity
            last = key
    require(not poly, "missing monomials")
    print("All diagonal coefficients agree over the rationals.")
    print("Nonzero sorted triples", count)
    print("Nonzero ordered entries", entries)
    print("SHA-256 of uncompressed JSON Lines", digest.hexdigest())


if __name__ == "__main__":
    main()
