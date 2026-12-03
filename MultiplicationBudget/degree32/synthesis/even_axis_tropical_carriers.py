"""Odd value-group and residue-torus compatibility on common faces of mixed positions."""
from collections import Counter
from functools import reduce
from math import gcd
from operator import xor
from pathlib import Path

from even_axis_binomial_closure import close
from even_axis_face_basis import short_basis
from even_axis_face_reduction import eliminate, primitive, system_polys
from even_axis_tropical_components import connected
from even_axis_two_adic import coefficients


def carriers(faces):
    original = {tuple(frozenset(r) for r in f) for f in faces.values()}
    seen = original.copy()
    frontier = original
    while frontier:
        new = set()
        for p in frontier:
            for q in original:
                combined = tuple(a & b for a, b in zip(p, q))
                if all(len(row) >= 2 for row in combined) and combined not in seen:
                    new.add(combined)
        seen.update(new)
        frontier = new
    return original, seen


def order_compatible(supports, heights, face):
    """Affine cost equalities must have a solution over the localization Z_(2)."""
    matrix = []
    for points, costs, ids in zip(supports, heights, face):
        i = min(ids)
        for j in sorted(ids - {i}):
            matrix.append([a-b for a,b in zip(points[j],points[i])] + [costs[i]-costs[j]])
    while matrix:
        reduced = []
        for row in matrix:
            common = gcd(*row[:-1])
            if not common:
                assert row[-1] == 0  # every face is already realized over Q
                continue
            if row[-1] % (common & -common):
                return False
            divisor = gcd(common, row[-1])
            reduced.append([n//divisor for n in row])
        if not reduced:
            break
        pivot = min(reduced, key=lambda r:sum(x != 0 for x in r))
        j = next(i for i,x in enumerate(pivot[:-1]) if x % 2)
        matrix = [
            [pivot[j]*x-row[j]*y for i,(x,y) in enumerate(zip(row,pivot)) if i != j]
            for row in reduced if row is not pivot
        ]
    return True


def witnessed(supports, faces):
    # alpha^3 = alpha+1; the bits give coefficients in the basis (1, alpha, alpha^2).
    powers = (1,2,4,3,6,7,5)
    lines = Path(__file__).with_name("even-axis-carrier-witnesses.txt").read_text().splitlines()
    points = [tuple(map(int,row)) for row in lines]
    assert len(set(points)) == len(points) == 116
    assert all(len(q) == 10 and all(x<7 for x in q) for q in points)
    remaining = set(faces)
    for point in points:
        allowed = []
        for i, row in enumerate(supports):
            values = [powers[sum(x*y for x,y in zip(point,m))%7] for m in row]
            patterns = {f[i] for f in remaining}
            allowed.append({idx for idx in patterns if reduce(xor,(values[j] for j in idx),0)==0})
        remaining = {f for f in remaining if any(ids not in ok for ids,ok in zip(f,allowed))}
    return set(faces) - remaining


def pull_nonzero(g, j, p, q):
    """Numerator of the necessary nonzero guard after setting x_j=q/p."""
    n = int(g.degrees()[j])
    if n <= 0:
        return g
    ring = g.context()
    blocks = {}
    for m,c in g.to_dict().items():
        blocks.setdefault(m[j],{})[m[:j]+(0,)+m[j+1:]] = c
    num = sum((ring.from_dict(row)*q**k*p**(n-k) for k,row in blocks.items()),ring.constant(0))
    return primitive(num)


def exclude(polys):
    bad, data = close(polys)
    if bad:
        return "binomial"
    fs = system_polys(data)
    guards = []
    while fs:
        steps = []
        fs, bad = eliminate(fs, pivots=steps)
        if bad:
            return "unit pivot"
        for j,p,q in steps:
            guards = [pull_nonzero(g,j,p,q) for g in guards] + [q]
            if any(not g for g in guards):
                return "lost torus coordinate"
            guards = [g for g in guards if len(g.to_dict())>1]
        if not fs:
            break
        if short_basis(fs,degree_cap=10,pair_cap=80)[0]:
            return "ideal consequence"
        # Every common factor of a guard is a unit at any candidate.
        new = []
        for f in fs:
            for g in guards:
                divisor = f.gcd(g)
                while divisor.total_degree() > 0:
                    f = f//divisor
                    divisor = f.gcd(g)
            if len(f.to_dict()) == 1:
                return "guard factor"
            new.append(f)
        if new == fs:
            break
        fs = new
    raise AssertionError("neither an odd-field witness nor an obstruction was supplied")


def main():
    supports, faces, _ = connected()
    _, heights = coefficients()
    primary, allfaces = carriers(faces)
    extra = allfaces - primary
    compatible = {f for f in extra if order_compatible(supports,heights,f)}
    good = witnessed(supports,compatible)
    trivial = {f for f in compatible if all(len(r)%2 == 0 for r in f)}
    assert len(allfaces)==4426 and len(extra)==4247 and len(compatible)==3683
    assert len(good)==685 and trivial<=good and len(trivial)==213
    stats = Counter()
    for face in compatible-good:
        polys = [[row[j] for j in sorted(ids)] for row,ids in zip(supports,face)]
        stats[exclude(polys)] += 1
    assert sum(stats.values())==2998
    print("4247 nonprimary common-face tuples: 564 value-group exclusions,",
          "2998 residue obstructions, 685 explicit torus witnesses over F8.")
    print("213 admit the F2 point.", dict(sorted(stats.items())))


if __name__ == "__main__":
    main()
