"""Integer certificates for the four mixed volumes.

The listed normals are candidate inequalities only. For each subset sum,
upper enumeration intersects those inequalities with the bounding box.
Every upper point is then exhibited as a convex combination of known
points of the actual sum. No facet completeness assertion is used.
"""

import json
from pathlib import Path

import numpy as np

from fixed_model import supports


HERE = Path(__file__).resolve().parent
TARGET = {"x": 924, "s0": 1176, "s1": 1086, "s2": 1140}


def unpack(p):
    return tuple((p >> (7*i)) & 127 for i in range(6))


def wide(t):
    return sum(int(c) << (12*i) for i, c in enumerate(t))


def convex_check(inner, outer, normals):
    """Certify every missing point by averaging two to five inner points."""
    assert inner <= outer
    # A coordinate is below 60, so 2*x == p+q has no base-128 carries.
    missing = [x for x in outer-inner if not any(2*x-p in inner for p in inner)]
    if not missing:
        return
    arr = np.array([unpack(t) for t in inner], dtype="int32")
    mx = (arr @ normals.T).max(0)
    for x in missing:
        point = np.array(unpack(x), dtype="int32")
        active = normals[normals @ point == mx]
        face = arr[np.all((arr @ active.T) == (active @ point), axis=1)]
        # Restrict the search to simultaneous supporting equalities. A
        # width of 12 bits exceeds 5*60, so integer sums remain exact.
        goal = wide(point)
        v = {wide(t) for t in face}
        if any(3*goal - a - b in v for a in v for b in v):
            continue
        pairs = {a+b for a in v for b in v}
        if any(4*goal - a in pairs for a in pairs):
            continue
        assert any(5*goal - a - b in v for a in pairs for b in pairs)


def upper_oracle(family, normals):
    pts = [np.array(sorted(p), dtype="int32") for p in family]
    maxima = np.array([p.max(0) for p in pts])
    assert all(p.min() >= 0 for p in pts)
    assert np.max(maxima.sum(0)) < 60 and np.max(np.abs(normals)) < 1000
    # Six coordinates and these bounds keep all dot products and slacks
    # below 2^31. The packed six-tuples use fewer than 42 bits.
    support = np.array([(p @ normals.T).max(0) for p in pts])
    radix = 1 << (7*np.arange(6, dtype="int64"))
    raw = [set((p @ radix).tolist()) for p in pts]

    def upper(mask):
        indices = [i for i in range(6) if (mask >> i) & 1]
        box = maxima[indices].sum(0, dtype=np.int32)
        heights = support[indices].sum(0, dtype=np.int32)
        least = (np.minimum(normals, 0) * box).sum(1, dtype=np.int32)
        slack = (heights - least)[None, :]
        packed = np.array([0], dtype="int64")
        # The slack reserves the least possible dot product of all as-yet
        # unassigned coordinates. Each prefix obtains its full interval.
        for j in (5, 4, 2, 3, 1, 0):
            w = normals[:, j]
            slack = slack + np.minimum(w, 0)*box[j]
            neg, pos = w < 0, w > 0
            upper_j = (slack[:, pos] // w[pos]).min(1, initial=box[j])
            lower_j = -(slack[:, neg] // (-w[neg])).min(1, initial=0)
            count = np.maximum(0, upper_j - lower_j + 1)
            idx = np.repeat(np.arange(len(packed)), count)
            values = (lower_j - np.cumsum(count) + count)[idx] + np.arange(len(idx))
            packed = packed[idx] + radix[j] * values
            if j:
                slack = slack[idx] - w * values.astype("int32")[:, None]
                assert np.all(slack >= 0)
        return set(packed.tolist())

    return raw, upper


def volume(tag, family, candidates):
    assert all(len(w) == 6 and all(type(n) is int and abs(n) < 1000 for n in w)
               for w in candidates)
    normals = np.array(candidates, dtype="int32")
    raw, upper = upper_oracle(family, normals)
    singles = [upper(1 << i) for i in range(6)]
    for actual, full in zip(raw, singles):
        convex_check(actual, full, normals)
    blocks = sorted(enumerate(singles), key=lambda p: -len(p[1]))
    sizes = {0: 1}

    def visit(mask, previous, remaining):
        for j, (i, points) in enumerate(remaining):
            new_mask = mask | (1 << i)
            inner = {x + y for x in previous for y in points}
            outer = upper(new_mask)
            convex_check(inner, outer, normals)
            sizes[new_mask] = len(outer)
            visit(new_mask, outer, remaining[j+1:])

    visit(0, {0}, blocks)
    assert set(sizes) == set(range(64))
    result = sum(n * (-1)**mask.bit_count() for mask, n in sizes.items())
    print(f"{tag} lattice counts checked {len(sizes)}, full sum {sizes[63]}, mixed volume {result}")
    return result


def check():
    normals = json.loads((HERE / "fixed_normals.json").read_text(encoding="ascii"))
    counts = {tag: volume(tag, family, normals[tag]) for tag, family in supports()}
    assert counts == TARGET
    assert counts["x"] - 3 == 921
    assert counts["s1"] + counts["s2"] - counts["s0"] == 1050


if __name__ == "__main__":
    check()
