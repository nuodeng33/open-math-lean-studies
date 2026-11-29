"""Exact all-input orbit identities and 3-local obstructions for MAX7.

On x0 <= ... <= x6, a symmetrized max of two sums of pairwise maxima is
an affine form plus hinges on primitive mixed-sign normals in gap coordinates.
The representation is exact on the closed chamber. A distinct mixed normal
has an interior wall away from all the others, so a vanishing function has
zero coefficient on each mixed normal. Symmetry covers every chamber.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
import random
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
from urllib.request import urlopen

import numpy as np

PIN = "8eccc53a9ce1111b8abd8b5443864373d9aa1301"
HASH = "b79aaaf423187cf5aaa51c9272799bf36198759dd018a1a286716cce7b1b53be"
EDGES = list(itertools.combinations_with_replacement(range(7), 2))
EDGE_INDEX = {e: i for i, e in enumerate(EDGES)}
PERMS = np.array(list(itertools.permutations(range(7))), dtype=np.int16)
ROW = np.arange(len(PERMS))
PAIR_FORM = []
PAIR_IMAGE = []
for i, j in EDGES:
    p, q = PERMS[:, i], PERMS[:, j]
    v = np.zeros((len(PERMS), 7), dtype=np.int16)
    v[ROW, np.maximum(p, q)] = 1
    PAIR_FORM.append(v)
    PAIR_IMAGE.append(np.minimum(p, q) * 7 + np.maximum(p, q))


def input_certificate():
    file = Path(__file__).with_name("max7_baseline.json")
    if file.exists():
        data = file.read_bytes()
    else:
        url = f"https://raw.githubusercontent.com/kilianar/max-relu-certificates/{PIN}/certificates/certificate_7_3.json"
        data = urlopen(url, timeout=30).read()
    if hashlib.sha256(data).hexdigest() != HASH:
        raise ValueError("Unexpected baseline certificate hash")
    return json.loads(data)


def encode(side):
    return tuple(EDGE_INDEX[tuple(sorted((i - 1, j - 1)))] for i, j in side)


def stabilizer(left, right):
    """Number of permutations preserving the unordered pair of edge multisets."""
    a = np.sort(np.stack([PAIR_IMAGE[i] for i in left], axis=1), axis=1)
    b = np.sort(np.stack([PAIR_IMAGE[i] for i in right], axis=1), axis=1)
    straight = (a == a[0]).all(axis=1) & (b == b[0]).all(axis=1)
    swapped = (a == b[0]).all(axis=1) & (b == a[0]).all(axis=1)
    return int((straight | swapped).sum())


def signature(left, right):
    a = sum(PAIR_FORM[i] for i in left)
    b = sum(PAIR_FORM[i] for i in right)
    delta = b - a
    gaps = np.cumsum(delta[:, :0:-1], axis=1)
    minimum = gaps.min(axis=1)
    maximum = gaps.max(axis=1)
    mixed = (minimum < 0) & (maximum > 0)
    first = np.argmax(gaps != 0, axis=1)
    flip = mixed & (gaps[ROW, first] < 0)
    use_b = flip | (minimum >= 0)
    linear = np.where(use_b[:, None], b, a).sum(axis=0)
    sig = {i: int(v) for i, v in enumerate(linear) if v}
    g = gaps[mixed]
    if len(g):
        g = g * np.where(flip[mixed, None], -1, 1)
        scales = np.gcd.reduce(np.abs(g), axis=1)
        prim = g // scales[:, None]
        # Base 65 gives unique keys for all per-side budgets <= 32.
        keys = np.zeros(len(prim), dtype=np.int64)
        for c in range(6):
            keys = keys * 65 + (prim[:, c] + 32)
        keys += 7
        order = np.argsort(keys)
        keys, scales = keys[order], scales[order]
        starts = np.r_[0, np.flatnonzero(keys[1:] != keys[:-1]) + 1]
        vals = np.add.reduceat(scales, starts)
        sig.update((int(k), int(v)) for k, v in zip(keys[starts], vals))
    div = stabilizer(left, right)
    if any(v % div for v in sig.values()):
        raise AssertionError("Orbit normalization is not integral")
    return {k: v // div for k, v in sig.items()}, div


def reduce_mod3(row, basis):
    v = {i: a % 3 for i, a in row.items() if a % 3}
    while v:
        i = max(v)
        p = basis.get(i)
        if p is None:
            break
        c = v[i]
        for j, b in p.items():
            z = (v.get(j, 0) - c * b) % 3
            if z:
                v[j] = z
            else:
                v.pop(j, None)
    return v


def insert(v, basis):
    residual = reduce_mod3(v, basis)
    if residual:
        pivot = max(residual)
        unit = residual[pivot]
        basis[pivot] = {j: a * unit % 3 for j, a in residual.items()}


def baseline(basis):
    total = defaultdict(Fraction)
    for term in input_certificate()["terms"]:
        left, right = map(encode, term["pair"])
        v, size = signature(left, right)
        coeff = Fraction(term["coefficient"])
        for j, n in v.items():
            total[j] += coeff * size * n
        insert(v, basis)
    target = {i: c for i, c in total.items() if c}
    if target != {6: 1}:
        raise AssertionError(f"Failed to recover 57-term published global identity: {target}")


def weighted_extensions():
    """Perturb the published 57 seed shapes at all existing incidences."""
    found = set()
    for term in input_certificate()["terms"]:
        a, b = map(encode, term["pair"])
        for e, h in itertools.product(sorted(set(a)), sorted(set(b))):
            for weight in (1, 2):
                left = tuple(sorted(a + (e,) * weight))
                right = tuple(sorted(b + (h,) * weight))
                key = tuple(sorted((left, right)))
                if key not in found:
                    found.add(key)
                    yield key


def solve(count, seed):
    basis = {}
    baseline(basis)
    print("published exact all-real identity verified; initial rank mod 3", len(basis), flush=True)
    ext = 0
    for left, right in weighted_extensions():
        v, _ = signature(left, right)
        insert(v, basis)
        ext += 1
    print("systematic degree 4/5 extensions", ext, "rank", len(basis), flush=True)
    rng = random.Random(seed)
    for i in range(count):
        degree = 4 + (i % 2)
        left = tuple(rng.choices(range(28), k=degree))
        right = tuple(rng.choices(range(28), k=degree))
        v, _ = signature(left, right)
        insert(v, basis)
    residual = reduce_mod3({6: 2}, basis)
    print("random extra seeds", count, "seed", seed, "final rank", len(basis))
    print("target 2*MAX7 mod-3 residual:", residual)
    if residual:
        print("No integer (or 3-local) solution for these orbit-sum generators.")
    else:
        print("Mod-3 target spanned; exact 3-local lifting still required.")
    # Every proper coordinate-subset maximum is available over Z localized
    # at 3, because an integer 2*MAX6 representation is known. These six
    # fully symmetric proper-face features enlarge Cheng's dictionary.
    for size in range(1, 7):
        insert({r: math.comb(r, size - 1) for r in range(7)}, basis)
    top = reduce_mod3({6: 2}, basis)
    print("after quotient by all symmetric proper subset maxima:", top)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--random-count", type=int, default=256)
    parser.add_argument("--seed", type=int, default=712)
    args = parser.parse_args()
    solve(args.random_count, args.seed)
