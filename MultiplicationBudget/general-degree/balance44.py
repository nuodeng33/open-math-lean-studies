"""Exact factor restrictions and subset sums for nine quartets at degree 44."""

import itertools
from math import comb

import sympy as sp
from flint import fmpq, fmpq_mat
from flint import fmpq_poly as P


def additive(coeffs, n, shift):
    idx = list(itertools.combinations(range(9), n))
    pos = {q: i for i, q in enumerate(idx)}
    B = fmpq_mat(len(idx), len(idx))
    for i, S in enumerate(idx):
        B[i, i] = -shift
        for j, s in enumerate(S):
            o = S[:j] + S[j + 1 :]
            if s < 8:
                if s + 1 not in o:
                    B[i, pos[o[:j] + (s + 1,) + o[j:]]] = 1
            else:
                for k, x in enumerate(coeffs):
                    if x and k not in o:
                        K = tuple(sorted((*o, k)))
                        B[i, pos[K]] -= (-1) ** (j - K.index(k)) * x
    return B.det()


def interp(vals):
    z = P([0, 1])
    a = P([])
    b = P([1])
    for i, v in enumerate(vals):
        a += b * ((v - a(i)) / b(i))
        b *= z - i
    return a


def detpoly(n, mu, x=False):
    shift = n - fmpq(8 * mu, 3)
    if x:
        shift = -shift

    def coeff(t):
        if x:
            return [-t, *([0] * 7), 1]
        return [fmpq(-t * comb(9, i) * (-9) ** i, 9**9) for i in range(8)] + [-1]

    return interp([additive(coeff(i), n, shift) for i in range(comb(8, n - 1) + 1)])


def change(Q):
    # q=1/tau=8^8 t/[9^9(t-1)]
    s = P([0, 8**8])
    u = P([-(9**9), 9**9])
    return sum(Q[i] * s**i * u ** (Q.degree() - i) for i in range(Q.degree() + 1))


def factor_tests():
    z, a, b, c, d, e, t = sp.symbols("z a b c d e t")
    L = z**3 + a * z * z + b * z + c
    tail = sp.rem(z**9, L**2 - z, z)
    eq = [tail.coeff(z, i) for i in range(2, 6)]

    def inconsistent(system, g):
        basis = sp.groebner(system, *g, domain=sp.QQ, order="grevlex")
        assert basis.reduce(sp.Integer(1))[1] == 0

    inconsistent(eq, [a, b, c])
    print("degree 12, residual when X^2 is present, unit ideal")
    H = t**2 + t + b
    B = H * (t**2 + c) + d
    A = t**6
    for i in range(1, 7):
        A -= sp.factor(sp.expand(H * B * A**2).coeff(t, 18 - i) / 2) * t ** (6 - i)
    R = sp.expand(H * B * (A * A - e * t))
    assert all(R.coeff(t, i) == 0 for i in range(12, 18))
    inconsistent([R.coeff(t, i) for i in range(3, 12)] + [a * e - 1], [a, b, c, d, e])
    print("degree 16, odd case, unit ideal")
    L = z**4
    for i in range(1, 5):
        L -= sp.factor(sp.expand((z + c) * L**2).coeff(z, 9 - i) / 2) * z ** (4 - i)
    R = sp.expand((z + c) * (L * L - z * (a * z + b) ** 2))
    eq = [R.coeff(z, i) for i in range(2, 5)]
    assert all(R.coeff(z, i) == 0 for i in range(5, 9))
    inconsistent([v.subs(c, 1) for v in eq], [a, b])
    for k in (a, b):
        inconsistent([v.subs(c, 0) for v in eq] + [d * k - 1], [a, b, d])
    print("degree 16, even case, all nonzero linear corrections excluded")


def run():
    factor_tests()
    for n, mu in [(6, 2), (5, 2), (5, fmpq(3, 2)), (4, fmpq(3, 2))]:
        A = detpoly(n, mu)
        J = A.gcd(A.derivative())
        assert A.degree() == comb(7, n - 1)
        if n == 6:
            assert J == P([-1, 1]) ** 9
        elif mu == 2:
            assert J == 1
        else:
            assert J == P([0, 1]) ** 9
        print(
            n, str(mu), "degree", A.degree(), "repeated factors gcd degree", J.degree()
        )
        if mu == 2:
            Q = detpoly(n, mu, True)
            assert A.gcd(change(Q)) == 1
            print("reciprocal degree", Q.degree(), "comparison gcd one")
    print("All exact determinant and polynomial checks passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    run()
