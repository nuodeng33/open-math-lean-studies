"""Exact small checks for the trace and word examples. Python 3.10+."""
from fractions import Fraction as Q
from math import comb
from itertools import product

if not __debug__:
    raise SystemExit("Run this check with assertions enabled.")


def solve(matrix, rhs):
    """Solve a nonsingular square system by rational row operations."""
    n = len(rhs)
    assert n == len(matrix) and all(len(row) == n for row in matrix)
    m = [list(map(Q, row)) + [Q(y)] for row, y in zip(matrix, rhs)]
    for i in range(n):
        j = next(j for j in range(i, n) if m[j][i])
        m[i], m[j] = m[j], m[i]
        m[i] = [v / m[i][i] for v in m[i]]
        for k in range(n):
            if i != k:
                m[k] = [v - m[k][i] * t for v, t in zip(m[k], m[i])]
    answer = [row[-1] for row in m]
    assert [sum(x*y for x, y in zip(row, answer)) for row in matrix] == list(rhs)
    return answer


def hermite_top(q):
    # Independent confluent interpolation of the reduced polynomial.
    # No constant through q. At 1 the Taylor coefficients are 1,2,0,...
    cols = range(q + 1, 2*q + 2)
    mat = [[comb(j, i) for j in cols] for i in range(q+1)]
    x = solve(mat, [1, 2] + [0]*(q - 1))
    assert x[-1] == 0
    assert q * x[-2] == (-1)**(q-1)*comb(2*q-2, q-1)
    return x[-2]


def check_cycle(d, delay, D):
    last = 0
    for q in range(1, 6*d*delay+1):
        if q % delay == 0:
            j = q // delay
            trace = sum((i+j) % d == i for i in range(d))
            if trace:
                last = (2*j-1)*D
        a = 2*D
        b = delay
        # Lower and upper periodic deficits for the record line.
        if q >= d*delay:
            assert b*D <= a*q-b*last <= b*D+a*(b*d-1)
            assert last == (2*d*(q//(delay*d))-1)*D
        if delay == 1 and q >= d:
            assert (2*(q-d)+1)*D <= last <= (2*q-1)*D


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def check_window(rows, weights):
    table = [[dot(x,y) for y in rows] for x in rows]
    values = sorted({v for row in table for v in row} - {0})
    def moment(j):
        return sum(a*b*v**j for a, row in zip(weights, table)
                   for b, v in zip(weights, row))
    for j in range(1, 6):
        # Enumerate actual ordered words independently.
        h = 0
        for w in product(range(len(rows[0])), repeat=j):
            z = 0
            for c, row in zip(weights, rows):
                term = c
                for a in w:
                    term *= row[a]
                z += term
            h += z*z
        assert h == moment(j)
    for base in [1, 2, 7, 11]:
        orders = range(base, base + len(values))
        x = solve([[v**j for v in values] for j in orders], [moment(j) for j in orders])
        for j in range(1, 23):
            assert dot(x,[v**j for v in values]) == moment(j)


def even_test(sign):
    # The rows represent unit vectors after division by sqrt(2).
    rows = [(0,0,0),(1,1,0),(-1,-1,0),(1,0,1),(0,sign,sign)]
    original = [[Q(dot(x,y),2) for y in rows] for x in rows]
    assert {x for row in original for x in row}-{0} == {1,-1,Q(1,2),Q(-1,2)}
    signal = [Q(1,32)]*4
    assert [original[i][i]/32 for i in range(5)] == [0]+signal
    g = [[sum((4*a)**j for j in range(1,9)) for a in row[1:]] for row in original[1:]]
    coeff = solve(g,signal)
    return [[a*a for a in row] for row in original], dot(coeff,signal)


def threshold(k,d,r):
    assert k >= 6 and d >= 2*k and r < 2*d
    g = Q(1,2*k+1)
    return g-(1-4*(Q(1,k)+g))/(4*(2*d-r))


def main():
    assert [hermite_top(q) for q in range(1,6)] == [1,-1,2,-5,14]
    for q in range(6,23):
        hermite_top(q)
    for d, delay, D in product(range(1,43),range(1,6),[1,2,7]):
        check_cycle(d,delay,D)
    assert all(2**i % 3 for i in range(300))
    print("Hermite orders 1..22 and 630 delayed cycle families OK")
    for c in product(range(-1,2), repeat=4):
        check_window([(0,0),(1,1),(-1,-1),(2,-1)], list(c))
    check_window([(0,0)], [1])
    print("Ordered words and four exact Vandermonde windows on 82 weighted tables OK")
    g1,p = even_test(1)
    g2,m = even_test(-1)
    assert g1 == g2
    assert p == Q(213853,5943920343040) < Q(391,10842112000) == m
    print("Equal even powers, unequal minimum squared norms",p,m)
    assert threshold(6,12,1) == Q(275,3588)
    assert threshold(6,12,23) == Q(11,156)
    for k in range(6,201):
        cutoff = 4*k-(k//2-2)
        assert threshold(k,2*k,cutoff) >= 0
        if cutoff+1 < 4*k:
            assert threshold(k,2*k,cutoff+1) < 0
    print("Fourth-power thresholds at k=6 and cutoffs for k=6..200, d=2k OK")


if __name__ == "__main__":
    main()
