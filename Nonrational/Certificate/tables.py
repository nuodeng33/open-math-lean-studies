"""Compare the Lean tables with the independently checked projective example.

Run python tables.py inside an unmodified checkout. The coordinate transformation
and the positive proportionality tests are exact in Z[t].
"""

from pathlib import Path
import re

from golden import O, add, dot, mul, pair, sign
import json
import golden13
import golden14
import family13
import family14

LEAN = Path(__file__).resolve().parents[1] / "Lean" / "Fourteen"
PHI = (1, 1)


def table(source, name, count):
    body = source.split(f"private def {name} :", 1)[1].split(":=", 1)[1].split("]]", 1)[0]
    values = [(int(a), int(b)) for a, b in re.findall(r"\(\s*(-?\d+)\s*,\s*(-?\d+)\s*\)", body)]
    assert len(values) == 5 * count
    return [values[i:i + 5] for i in range(0, len(values), 5)]


def proportional(a, b):
    """The two nonzero vectors differ by a strictly positive scale factor."""
    i = next(i for i, x in enumerate(a) if pair(x) != O)
    return sign(a[i]) == sign(b[i]) and all(
        mul(a[i], y) == mul(b[i], x) for x, y in zip(a, b)
    )


def positive_interval(x):
    a, b = x
    return 5 * a + 3 * b > 0 and 8 * a + 5 * b > 0


def check(example, prefix):
    L, P, facets = example.L, example.P, example.facets
    n, m = len(L), len(facets)
    forms = example.validate(P)
    source = (LEAN / (prefix + "Real.lean")).read_text(encoding="utf-8")
    rays = table(source, "rays", n)
    normals = table(source, "normals", m)
    basic = (LEAN / (prefix + "Basic.lean")).read_text(encoding="utf-8")
    mask_data = basic.split("def masks :", 1)[1].split("![", 1)[1].split("]", 1)[0]
    masks = [int(x) for x in mask_data.split(",")]
    assert masks == [sum(1 << L.index(c) for c in name) for name in facets]

    for c, ray in zip(L, rays):
        p = P[c]
        sigma = dot(p, [PHI, PHI, PHI, 1, 1])
        assert proportional(ray, [sigma, *p[:4]])
        assert positive_interval(ray[0])
    for i, (name, normal) in enumerate(zip(facets, normals)):
        pulled_back = [add(x, mul(normal[0], PHI)) for x in normal[1:4]]
        pulled_back.extend([add(normal[0], normal[4]), normal[0]])
        assert proportional(pulled_back, forms[name])
        for j, ray in enumerate(rays):
            z = dot(normal, ray)
            if (masks[i] >> j) & 1:
                assert z == O
            else:
                assert positive_interval(z)
    print(f"The Lean rays, forms, masks and all {m*n} signs agree with the example.")


    return masks


def numbers(source, name, lengths):
    body = source.split(f"def {name} :", 1)[1].split(":=", 1)[1].split("]]", 1)[0]
    ints = list(map(int, re.findall(r"-?\d+", body)))
    x, y, z = lengths
    assert len(ints) == x * y * z
    return [[ints[(i*y+j)*z:(i*y+j+1)*z] for j in range(y)] for i in range(x)]


def check_family(n, prefix, masks, family):
    data = family.verify()
    path = Path(__file__).with_name(f"family{n}.json")
    assert json.loads(path.read_bytes()) == json.loads(json.dumps(data))
    assert data["masks"] == masks
    m = len(masks)
    src = (LEAN / (prefix + "Limit.lean")).read_text(encoding="utf-8")
    assert numbers(src, "points", (n, 5, 3)) == data["points"]
    assert numbers(src, "forms", (m, 5, 5)) == data["forms"]
    print("All polynomial coefficients match the Lean data.")


def matrix_rank(rows):
    from fractions import Fraction
    a = [list(map(Fraction, row)) for row in rows]
    count = 0
    for col in range(len(a[0])):
        pivot = next((k for k in range(count, len(a)) if a[k][col]), None)
        if pivot is None:
            continue
        a[count], a[pivot] = a[pivot], a[count]
        for k in range(count+1, len(a)):
            scale = a[k][col] / a[count][col]
            a[k] = [x - scale*y for x,y in zip(a[k],a[count])]
        count += 1
    return count


def check_repair(n, prefix, masks):
    src = (LEAN / (prefix + "Repair.lean")).read_text(encoding="utf-8")
    m = len(masks)
    pts = numbers(src, "columns", (n, 5, 1))
    vecs = numbers(src, "tests", (m, 5, 1))
    slacks = [[sum(a[0]*b[0] for a,b in zip(p,f)) for p in pts] for f in vecs]
    assert matrix_rank(slacks) == 5
    row, other, extra = (3, 5, 1) if n == 13 else (16, 19, 2)
    assert slacks[row][-1] == extra
    perm = list(range(n))
    perm[2], perm[5], perm[4], perm[7] = 5, 2, 7, 4
    assert all(bool(masks[row] >> i & 1) == (slacks[other][perm[i]] == 0) for i in range(n))
    slacks[row][-1] -= extra
    assert matrix_rank(slacks) == 6
    for f in range(m):
        for i in range(n):
            assert slacks[f][i] == 0 if masks[f] >> i & 1 else slacks[f][i] > 0
    print("The integral repair, ranks 5 and 6, and relabelling agree.")


if __name__ == "__main__":
    for size, module, prefix, fam in [(13, golden13, "Thirteen", family13),
                                       (14, golden14, "", family14)]:
        mask = check(module, prefix)
        check_repair(size, prefix, mask)
        check_family(size, prefix, mask, fam)
