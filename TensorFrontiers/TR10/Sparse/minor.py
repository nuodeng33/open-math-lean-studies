#!/usr/bin/env python3
"""Find a nonzero maximal flattening minor, using only the sparse array."""

import gzip
import heapq
import json
from collections import defaultdict
from pathlib import Path

DATA = Path(__file__).with_name("tr10-9215.jsonl.gz")
N = 9215
MOD = 2**31 - 1


def require(condition, message):
    if not condition:
        raise ValueError(message)


def blocks():
    """Use V for repeated indices, J for the rest. The lower-left block vanishes."""
    vertices = set()
    with gzip.open(DATA, "rb") as stream:
        for line in stream:
            i, j, k, _, _ = json.loads(line)
            if i == j:
                vertices.add(i)
            if j == k:
                vertices.add(k)
    labels = set(range(N)) - vertices
    left, right = defaultdict(dict), defaultdict(dict)
    last = (-1, -1, -1)
    with gzip.open(DATA, "rb") as stream:
        for line in stream:
            i, j, k, a, b = json.loads(line)
            require(last < (i, j, k) and 0 <= i <= j <= k < N, "index order")
            last = (i, j, k)
            require(a != 0 and b > 0, "fraction")
            aux = [x for x in last if x in labels]
            if not aux:
                continue
            require(len(aux) == 1 and b == 1, "block structure")
            t = aux[0]
            u, v = [x for x in last if x in vertices]
            if a % MOD:
                left[t, u][v] = a % MOD
                left[t, v][u] = a % MOD
                right[u, v][t] = a % MOD
    # Retain one of the left columns (t, u) for each t.
    representatives = {t: (t, u) for t, u in sorted(left)}
    return vertices, labels, {k: left[k] for k in representatives.values()}, right


def minor(columns, rows):
    """Sparse column elimination. Row and column order both follow the pivots."""
    incident = {i: set() for i in rows}
    for col, vector in columns.items():
        for i in vector:
            incident[i].add(col)
    queue = [(len(v), i) for i, v in incident.items() if v]
    heapq.heapify(queue)
    pivots = []
    det = 1
    while queue:
        degree, i = heapq.heappop(queue)
        if len(incident[i]) != degree:
            continue
        col = min(incident[i], key=lambda t: (len(columns[t]), t))
        pivot = columns.pop(col)
        inverse = pow(pivot[i], -1, MOD)
        require(inverse * pivot[i] % MOD == 1, "nonunit pivot")
        pivots.append((i, col))
        det = det * pivot[i] % MOD
        for j in pivot:
            incident[j].remove(col)
        for t in list(incident[i]):
            target = columns[t]
            multiple = target[i] * inverse % MOD
            for j, v in pivot.items():
                previous = target.get(j, 0)
                value = (previous - multiple * v) % MOD
                if value:
                    target[j] = value
                    if not previous:
                        incident[j].add(t)
                elif previous:
                    del target[j]
                    incident[j].remove(t)
        require(not incident[i], "pivot row did not clear")
        for j in pivot:
            if incident[j]:
                heapq.heappush(queue, (len(incident[j]), j))
    require(len(pivots) == len(rows) and {i for i, _ in pivots} == rows, "rank loss")
    require(len({c for _, c in pivots}) == len(rows) and det, "singular minor")
    return pivots, det


def replay(block, pivots):
    """Independently eliminate only the selected square matrix, in row form."""
    data = {i: {} for i, _ in pivots}
    for t, (_, column) in enumerate(pivots):
        for i, a in block[column].items():
            data[i][t] = a
    basis = []
    det = 1
    for pos, (i, _) in enumerate(pivots):
        row = data.pop(i)
        while row:
            j = min(row)
            if j == pos:
                break
            require(j < pos, "unexpected zero on diagonal")
            a = row[j]
            for t, b in basis[j].items():
                u = (row.get(t, 0) - a*b) % MOD
                if u:
                    row[t] = u
                else:
                    row.pop(t, None)
        det = det * row[pos] % MOD
        unit = pow(row[pos], -1, MOD)
        basis.append({j: a*unit % MOD for j, a in row.items()})
        require(basis[-1][pos] == 1, "normalization")
    return det


def main():
    vertices, labels, left, right = blocks()
    require(len(vertices) + len(labels) == N, "dimensions")
    left_order, a = minor(left, vertices)
    right_order, b = minor(right, labels)
    _, _, left, right = blocks()
    require(replay(left, left_order) == a, "left determinant")
    require(replay(right, right_order) == b, "right determinant")
    require(a*b % MOD != 0, "zero determinant")
    print("Block dimensions", len(vertices), len(labels))
    print("Diagonal block determinants modulo", MOD, "are", a, b)
    print("Residue of the full integer determinant", a*b % MOD)
    print("Flattening rank over the complex numbers", N)


if __name__ == "__main__":
    main()
