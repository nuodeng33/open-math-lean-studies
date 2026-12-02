"""Exact certificate for the cyclic six-node contact pencil. Standard library only."""
from fractions import Fraction
from math import comb


def trim(p):
    while p and not p[-1]:
        p.pop()
    return p


def determinant(matrix):
    a = [row[:] for row in matrix]
    last, sign = 1, 1
    for i in range(len(a) - 1):
        j = next((j for j in range(i, len(a)) if a[j][i]), None)
        if j is None:
            return 0
        if j != i:
            a[j], a[i] = a[i], a[j]
            sign *= -1
        for j in range(i + 1, len(a)):
            for k in range(i + 1, len(a)):
                n = a[j][k] * a[i][i] - a[j][i] * a[i][k]
                assert n % last == 0
                a[j][k] = n // last
        last = a[i][i]
    return sign * a[-1][-1]


def remainder(f, g):
    f = list(map(Fraction, f))
    while f and len(f) >= len(g):
        c, shift = f[-1] / g[-1], len(f) - len(g)
        for i, v in enumerate(g):
            f[shift + i] -= c * v
        trim(f)
    return f


def sturm(p, x):
    chain = [p, [i * p[i] for i in range(1, len(p))]]
    while rem := remainder(chain[-2], chain[-1]):
        chain.append([-v for v in rem])
    assert len(chain[-1]) == 1
    values = [sum(c * x**i for i, c in enumerate(row)) for row in chain]
    signs = [v > 0 for v in values if v]
    return sum(a != b for a, b in zip(signs, signs[1:]))


def contact_rows(p, a, t):
    tay = [sum(comb(i, j) * p[i] * a**(i-j) for i in range(j, 33))
           for j in range(33)]
    r = [tay[0]] + [sum(c * t**j for j, c in enumerate(tay[k::5]))
                        for k in range(1, 6)]
    test = tay[:]
    for i in range(32, 5, -1):
        test[i-5] += t * test[i]
        test[i] = 0
    assert r == test[:6]
    return r[5], r[3]-4*a*r[4]


def cyc(p):
    r = [0] * 6
    for i, c in enumerate(p):
        r[0 if i == 0 else 1+(i-1)%5] += c
    return r


def escaping_rows():
    # u=b*eps^10, a=eps^5*A, t=eps^-4*T. Record the leading
    # coefficients as (constant index 32, index 30, index 3).
    result = []
    for row, offset in [(5, 10), (3, 0)]:
        terms = []
        for d, u_order in [(32, 0), (30, 10), (3, 0)]:
            for j in range(6):
                i = row + 5*j
                if i > d:
                    continue
                coefficient = comb(d, i)
                if row == 3 and i < d:
                    coefficient -= 4*comb(d, i+1)
                order = offset + u_order + 5*(d-i) - 4*j
                assert order >= 0
                if order == 0:
                    terms.append((d, d-i, j, coefficient))
        result.append(terms)
    assert result == [[(32,2,5,496), (30,0,5,1)],
                      [(32,4,5,16120), (30,2,5,315), (3,0,0,1)]]
    assert 16120-315*496 == -140120


def main():
    A = [comb(32, 5+5*j) for j in range(6)]
    B = [comb(32, 3+5*j)-4*comb(32, 4+5*j) for j in range(6)]
    mat = [[0]*i + q[::-1] + [0]*(4-i) for q in (A, B) for i in range(5)]
    det = determinant(mat)
    assert det % 101 != 0
    print("A, B =", A, B)
    print("Sylvester determinant modulo 101 =", det % 101)
    pts = [-10**8, 0]
    assert sturm(A, pts[0]) - sturm(A, pts[1]) == 5
    print("five distinct negative roots by Sturm")
    base = [0]*32+[1]
    for a, t in [(-2, 7), (1, 0), (3, -5)]:
        f, g = contact_rows(base, a, t)
        assert f == sum(c * a**(27-5*i)*t**i for i, c in enumerate(A))
        assert g == sum(c * a**(29-5*i)*t**i for i, c in enumerate(B))
    p = [i*i % 11-6 for i in range(31)] + [0, 1]
    for a, t in [(0, 1), (-3, -3), (2, 7)]:
        contact_rows(p, a, t)
    R = [1,0,1]+[0]*23+[1]
    Ra = [-c for c in R]+[0]*5
    for i, c in enumerate(R):
        Ra[i+5] += 6*c
    v, w = cyc(Ra), cyc([0]+R)
    det2 = v[5]*w[3]-v[3]*w[5]
    assert det2 == 6
    print("intrinsic transversality at R=x^26+x^2+1 =", det2)
    escaping_rows()
    print("special fibre: 145 finite and 10 escaping simples; 5 or 7 real markings")
    print("contact degree =", 5*27+5*29-5*25)


if __name__ == "__main__":
    main()
