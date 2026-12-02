"""Twelve weighted rows, and an exact ten-evaluation interpolation of three variables."""

from fractions import Fraction as Q
from itertools import combinations

from verify_contact import (HEADS, SLICE_FACTOR, add, coefficient, determinant,
                            mul, power, reduced_output, scale, trim, wires)


FIFTH = {'A': 16, 'B': 20, 'C': 24}
PAIRS = tuple(combinations(range(3), 2))
REGULAR_ROWS = {'A': (18, 19, 22), 'B': (14, 15), 'C': (14, 15)}


def weights(chart):
    degrees = [0, 1, 2, 4, 8, 12, FIFTH[chart], 32]
    source = [1, 2, 3, 5]
    for heads in HEADS[chart]:
        for head in heads:
            source.extend(degrees[head]-degrees[j] for j in range(1, head))
    target = sorted(32-i for i in range(32) if i not in degrees)
    return source, target


def residual(chart, pars, target):
    bank = wires(chart, pars[0], pars[1:])
    r = add(bank[-1], scale(target, -1))
    for b in reversed(bank[:-1]):
        r = add(r, scale(b, -coefficient(r, len(b)-1)))
    return r


def layout(chart):
    sw, tw = weights(chart)
    piv = {}
    for j, w in enumerate(sw):
        if w in tw:
            test = [0]*25
            test[j] = 1
            c = coefficient(residual(chart, test, [0]*32+[1]), 32-w)
            if c:
                piv[w] = (j, c)
    free = [j for j in range(25) if j not in {i for i, _ in piv.values()}]
    low = [j for j in free if sw[j] < 10]
    high = [j for j in free if sw[j] >= 10]
    assert (len(piv), len(low), len(high)) == (13, 9, 3)
    return sw, tw, piv, low, high


def equations(chart, layout_data, poly, fixed, variables):
    _, tw, piv, low, high = layout_data
    v = [Q(0)]*25
    for j,c in zip(low+high, list(fixed)+list(variables)):
        v[j] = c
    rows = []
    for w in tw:
        c = coefficient(residual(chart, v, poly), 32-w)
        if w in piv:
            j, slope = piv[w]
            v[j] = -Q(c, slope)
        else:
            rows.append(c)
    return rows, v


def quadrics(chart, data, poly, fixed):
    """Columns have order 1, z0,z1,z2, z0²,z1²,z2², z0z1,z0z2,z1z2."""
    def value(point):
        return equations(chart, data, poly, fixed, point)[0]

    origin = value([0, 0, 0])
    columns = [origin]
    squares, positive = [], []
    for i in range(3):
        e = [int(j == i) for j in range(3)]
        plus, minus = value(e), value([-x for x in e])
        positive.append(plus)
        columns.append([Q(a-b, 2) for a, b in zip(plus, minus)])
        squares.append([Q(a+b, 2)-c for a,b,c in zip(plus,minus,origin)])
    columns.extend(squares)
    for i,j in PAIRS:
        both = value([int(k in (i,j)) for k in range(3)])
        columns.append([m-a-b+c for m,a,b,c in zip(both,positive[i],positive[j],origin)])
    return list(zip(*columns))


def affine_rank(rows):
    a = [list(row[1:4]) for row in rows if not any(row[4:])]
    rank = 0
    for j in range(3):
        pivot = next((i for i in range(rank,len(a)) if a[i][j]), None)
        if pivot is None:
            continue
        a[pivot], a[rank] = a[rank], a[pivot]
        for i in range(rank+1, len(a)):
            c = Q(a[i][j], a[rank][j])
            a[i] = [x-c*y for x,y in zip(a[i],a[rank])]
        rank += 1
    return rank


def common_real_root(polynomials):
    g = []
    for f in polynomials:
        a, b = g, trim(f)
        while b:
            while a and len(a) >= len(b):
                shift = len(a)-len(b)
                c = Q(a[-1], b[-1])
                a = trim([x-c*coefficient(b, j-shift) if j >= shift else x
                          for j,x in enumerate(a)])
            a,b = b,a
        g = a
    if not g or len(g) == 2:
        return True
    if len(g) == 1:
        return False
    assert len(g) == 3
    return g[1]**2 >= 4*g[2]*g[0]


def regular_test(chart, data, poly, fixed):
    """Exact on this minor's nonvanishing locus. None reports a vanishing minor."""
    assert poly[31] == 0
    sw, tw, piv, _, high = data
    forms = quadrics(chart, data, poly, fixed)
    row_weights = [w for w in tw if w not in piv]
    indexes = REGULAR_ROWS[chart]
    assert max(indexes) < 2*min(sw[j] for j in high)
    selected = [forms[row_weights.index(w)] for w in indexes]
    rank = len(selected)
    matrix = [list(row[1:1+rank]) for row in selected]
    det = determinant(matrix)
    if not det:
        return det, None

    def remaining(t):
        rhs = [-row[0]-(row[3]*t if rank==2 else 0) for row in selected]
        z = []
        for j in range(rank):
            m = [r[:j]+[b]+r[j+1:] for r,b in zip(matrix,rhs)]
            z.append(Q(determinant(m), det))
        if rank == 2:
            z.append(t)
        mon = [1, *z, *(x*x for x in z), *(z[i]*z[j] for i,j in PAIRS)]
        return [sum(a*b for a,b in zip(row,mon)) for row in forms]

    c = remaining(0)
    if rank == 3:
        return det, not any(c)
    minus, plus = remaining(-1), remaining(1)
    polys = [[v,Q(p-m,2),Q(p+m,2)-v] for v,m,p in zip(c,minus,plus)]
    return det, common_real_root(polys)


def main():
    assert common_real_root([[], []]) and not common_real_root([[1]])
    assert common_real_root([[1,-2,1], [-1,1]]) and not common_real_root([[1,0,1]])
    for chart in HEADS:
        data = layout(chart)
        sw, tw, piv, low, high = data
        z = [Q(0)] + [Q((7*j+3) % 11-5, 2) for j in range(24)]
        bank = wires(chart, z[0], z[1:])
        r = reduced_output(add(bank[7], scale(bank[6], Q(7,3))), bank[3:6])
        target = mul(SLICE_FACTOR, r)
        fixed, known = [z[j] for j in low], [z[j] for j in high]
        eqs, recovered = equations(chart, data, target, fixed, known)
        assert not any(eqs) and recovered == z
        forms = quadrics(chart, data, target, fixed)
        for sample in (known, [Q(2, 3), Q(-3, 5), Q(7, 2)]):
            mon = [1, *sample, *(v*v for v in sample), *(sample[i]*sample[j] for i,j in PAIRS)]
            assert [sum(a*b for a,b in zip(row,mon)) for row in forms] == equations(chart,data,target,fixed,sample)[0]
        # An independently specified target need not have any preimage.
        probe = add(power([1, 1], 26), [1])
        probe_target = mul(SLICE_FACTOR, probe)
        other_forms = quadrics(chart, data, probe_target, fixed)
        sample = [Q(1, 5), Q(5, 4), Q(-4, 3)]
        mon = [1, *sample, *(v*v for v in sample), *(sample[i]*sample[j] for i,j in PAIRS)]
        assert [sum(a*b for a,b in zip(row,mon)) for row in other_forms] == equations(chart,data,probe_target,fixed,sample)[0]
        print(chart, 'high weights', sorted(sw[j] for j in high), 'residual weights', [w for w in tw if w not in piv])
        print('  pivot slopes', [piv[w][1] for w in sorted(piv)], 'affine rank at rational slice witness', affine_rank(forms))
        det, ok = regular_test(chart, data, target, fixed)
        assert ok and det == {'A':2,'B':Q(-49,4),'C':-9}[chart]
        print('  selected minor', det, 'nine-parameter test:', ok)


if __name__ == '__main__':
    main()
