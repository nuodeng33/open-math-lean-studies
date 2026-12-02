"""Exact low-product lengths on W=V4 and Z=V6 in characteristic zero."""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import comb


def rank(columns):
    pivots = {}
    for col in columns:
        col = {k: Fraction(v) for k, v in col.items() if v}
        while col:
            k = min(col)
            if k not in pivots:
                lead = col[k]
                pivots[k] = {j: x / lead for j, x in col.items()}
                break
            a = col[k]
            for j, b in pivots[k].items():
                col[j] = col.get(j, 0) - a * b
                if not col[j]:
                    del col[j]
    return len(pivots)


def missing_next_to_top(a, b):
    # V8 box after stripping all finite roots. Multiplication by e_(a-1)
    # is the unsigned vertical-strip rule in the rectangular Schur basis.
    basis = [tuple(reversed(p)) for p in
             combinations_with_replacement(range(b + 1), a)]
    columns = []
    for p in basis:
        col = {}
        for indices in combinations(range(a), a - 1):
            q = list(p)
            for j in indices:
                q[j] += 1
            if q[0] <= b and all(s >= t for s, t in zip(q, q[1:])):
                col[tuple(q)] = 1
        columns.append(col)
    assert len(basis) == comb(a+b, a)
    return len(basis) - rank(columns)


def direct_quotient_dimension(a, b):
    # Independently truncate the positively graded homogeneous quotient
    # k[c_1,...,c_a]/(c_(a-1), h_(b+1),...,h_(b+a)).
    # The full complete intersection has top weight ab.
    weights = [j for j in range(1, a+1) if j != a-1]
    zero = (0,) * len(weights)
    monomials = [{zero}] + [set() for _ in range(a*b)]
    inv = [{zero: 1}]
    for n in range(1, a*b+1):
        inv_n = {}
        for idx, w in enumerate(weights):
            if w > n:
                continue
            for e in monomials[n-w]:
                ee = list(e)
                ee[idx] += 1
                monomials[n].add(tuple(ee))
            if n <= a+b:
                for e, c in inv[n-w].items():
                    ee = list(e)
                    ee[idx] += 1
                    ee = tuple(ee)
                    inv_n[ee] = inv_n.get(ee, 0) - c
        if n <= a+b:
            inv.append(inv_n)
    total = 0
    for n, mons in enumerate(monomials):
        cols = []
        for j in range(b+1, min(a+b,n)+1):
            for e in monomials[n-j]:
                cols.append({tuple(x+y for x,y in zip(t,e)): c
                             for t,c in inv[j].items()})
        total += len(mons) - rank(cols)
    return total


def quotient_coeffs(T, f):
    # Input and output arrays in descending order, f monic.
    work = T[:]
    n = len(T) - len(f) + 1
    for j in range(n):
        for k in range(1, len(f)):
            work[j+k] -= work[j] * f[k]
    return work[:n]


def multiply(a, b):
    ret = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            ret[i+j] += x * y
    return ret


def check_power_span(h, r):
    T = [1] + [j*j-5*j+11 for j in range(1, h+5)]
    columns = []
    for s in range(h*r+1):
        L = quotient_coeffs(T, [1,s,0,0,0])
        a = [1]
        for _ in range(r):
            a = multiply(a, L)
        columns.append(dict(enumerate(a)))
    assert rank(columns) == h*r+1


if __name__ == "__main__":
    for h in range(1,7):
        for r in range(1, 8//h+2):
            check_power_span(h, r)
    full = [comb(7,5-i) for i in range(5)]
    sparse = [missing_next_to_top(6-i, 2+i) for i in range(5)]
    assert sparse == [direct_quotient_dimension(6-i,2+i) for i in range(5)]
    print("U=V5, Z=V6, local lengths", full)
    print("U=V4+<T6>, Z=V6, local lengths", sparse)
    print("Finite-root assignment totals:",
          [sum(comb(4,i)*row[i] for i in range(5)) for row in (full,sparse)])
    assert sum(comb(4,i)*full[i] for i in range(5)) == comb(11,5)
