"""Exact finite checks for note 12. Standard Python 3.10+, no external packages.
Run with assertions enabled. Formal local-ring and period arguments are in the note.
"""
from fractions import Fraction as Q
from math import comb
from itertools import combinations

# Each tuple is (coefficient, x, y, z, w exponents).
F = [(1, 0, 0, 6, 1), (1, 0, 0, 1, 6),
     (1, 6, 0, 1, 0), (-1, 0, 6, 1, 0),
     (1, 5, 1, 0, 1), (1, 1, 5, 0, 1)]


def monomials(d):
    return [(a, b, c, d-a-b-c) for a in range(d+1)
            for b in range(d-a+1) for c in range(d-a-b+1)]


def add(s, i, value, p):
    value = (s.get(i, 0) + value) % p
    if value:
        s[i] = value
    else:
        s.pop(i, None)


def rank_mod(rows, p):
    piv = {}
    for row in rows:
        s = row.copy()
        while s:
            i = min(s)
            v = s[i]
            if i not in piv:
                inv = pow(v, -1, p)
                piv[i] = [(j, inv*c % p) for j, c in s.items()]
                break
            for j, c in piv[i]:
                add(s, j, -v*c, p)
    return len(piv)


def jacobian_multiples(d, p):
    """Each of the four partial derivatives times each monomial of degree d-6."""
    ids = {x: i for i, x in enumerate(monomials(d))}
    for h in range(4):
        g = []
        for c, *m in F:
            coeff = (c*m[h]) % p
            if coeff:
                m[h] -= 1
                g.append((coeff, m))
        for a, b, c, d0 in monomials(d-6):
            s = {}
            for v, (i, j, k, l) in g:
                add(s, ids[i+a, j+b, k+c, l+d0], v, p)
            yield s


def restriction(m):
    """Four lines (0,a,0,b), (a,0,0,b), (a,a,b,0), (a,-a,b,0).
    Return nonzero coefficients indexed by line and a-degree.
    """
    i, j, k, l = m
    row = {}
    if not i and not k:
        row[0, j] = 1
    if not j and not k:
        row[1, i] = 1
    if not l:
        row[2, i+j] = 1
        row[3, i+j] = (-1)**j
    return row


def vanishes(terms):
    coeff = {}
    for v, *m in terms:
        for pos, x in restriction(m).items():
            coeff[pos] = coeff.get(pos, 0) + v*x
    return not any(coeff.values())


def check_surface():
    assert all(sum(m) == 7 for _, *m in F)
    assert vanishes(F)
    assert vanishes([(1, 1, 1, 0, 1)])  # K1
    assert vanishes([(1, 2, 0, 1, 0), (-1, 0, 2, 1, 0)])  # K2
    for d in [3, 7]:
        rows = [{k: v % 11 for k, v in restriction(m).items()} for m in monomials(d)]
        r = rank_mod(rows, 11)
        assert r == 2*(2*d+1)
        print("d =", d, "rank of simultaneous restriction =", r)
    r = rank_mod(jacobian_multiples(21, 11), 11)
    assert r == comb(24, 3) == 2024
    print("Septic partial derivatives, degree 21, rank mod 11 =", r)
    # Independent prime and variable-order check.
    rows = ({2023-j: c for j, c in s.items()} for s in jacobian_multiples(21, 13))
    r2 = rank_mod(rows, 13)
    assert r2 == 2024
    print("Reverse monomial order check, rank mod 13 =", r2)


def neuron_rows(k):
    for j in range(1, 3*k+1):
        row = []
        for i in range(1, k+1):
            t = Q(2**(i*j)-1, 2**(i*j)+1)
            row += [t, j*(1-t*t), -2*j*j*t*(1-t*t)]
        yield row


def determinant(rows):
    a = [list(x) for x in rows]
    d = Q(1)
    for i in range(len(a)):
        k = next((j for j in range(i, len(a)) if a[j][i]), None)
        if k is None:
            return Q(0)
        if i != k:
            a[i], a[k] = a[k], a[i]
            d = -d
        v = a[i][i]
        d *= v
        for j in range(i+1, len(a)):
            t = a[j][i]/v
            for l in range(i, len(a)):
                a[j][l] -= t*a[i][l]
    return d


def check_network():
    for k in range(1, 7):
        rows = list(neuron_rows(k))
        det = determinant(rows)
        assert det != 0
        if k == 2:
            assert (det.numerator % 101, det.denominator % 101) == (83, 86)
            print("k = 2, exact 6 by 6 determinant =", det)
            # The four columns for fixed output weights have rank four.
            cols = [1, 2, 4, 5]
            vals = [determinant([[rows[i][j] for j in cols] for i in inds])
                    for inds in combinations(range(6), 4)]
            assert all(vals)
            print("Fixed readout, number of nonzero 4 by 4 minors =", sum(map(bool, vals)))
    print("k = 1,...,6: all matrices at h=log(2)/2 are nonsingular")


def check_bias():
    for active, n, expect in [(True, 12, 45), (False, 10, 54)]:
        rows = []
        for j in range(1, n+1):
            row = []
            for i in (1, 2):
                t = Q(2**(i*j)-1, 2**(i*j)+1)
                p = 1-t*t
                q = -2*t*p
                if active:
                    row.append(t)
                row += [p, j*p, q, j*q, j*j*q]
            rows.append(row)
        v = determinant(rows)
        assert v.denominator % 101
        z = (v.numerator*pow(v.denominator, -1, 101)) % 101
        print("With biases, columns:", n, "det mod 101:", z)
        assert z == expect


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    check_surface()
    check_network()
    check_bias()
    print("PASS: finite checks only")
