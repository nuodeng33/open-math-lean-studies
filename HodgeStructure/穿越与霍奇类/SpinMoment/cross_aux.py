"""A tested auxiliary retains an exact amplitude on both sides of the crossing."""
from math import comb
from aux_table import auxiliary
from sg_exterior import (
    D, EPS, F, M, P, VIN, W, ax, coeff, dual_column, fm, inner, low, lower,
    merge, mul, parity, prime16, reflection, scale, shift, sumof, wpow,
)
from sg_power import signed_square


def data(n, B):
    m2 = F(9, 8)
    J = sumof(*(scale(F(e, 128), fm(vi, dual_column(vi))) for e, vi in zip(EPS, VIN)))
    V = [parity(m, 2) for m in M]
    z0 = ax(J, 2, W)
    b = wpow(n)
    v = [scale(n, mul(wpow(n-1), m)) for m in V]
    z = sumof(scale(n, mul(wpow(n-1), z0)),
              scale(m2/2*comb(n, 2), mul(wpow(n-2), signed_square(V))))
    a = inner(b, B)
    c = inner(z, B)
    h = scale(F(1, 8), inner(lower(P[0], v[0]), B))
    assert reflection(B) == B
    assert coeff(low(b, B), D) == prime16(a)
    assert coeff(low(z, B), D) == prime16(c)
    for vi, pi, e in zip(v, P, EPS):
        assert not inner(vi, B)
        l = low(vi, B)
        expected = merge(*((v, {j: pi, j+2: scale(e, shift(pi, 16))})
                           for j, v in h.items()))
        assert l == expected
    return a, c, h


def values(polys, t):
    a, c, h = polys
    def ev(poly, d=0):
        return sum(y*t**(j-d)*(j if d else 1) for j, y in poly.items() if j >= d)
    A = ev(a)
    H = ev(h)
    C = ev(c)/A
    d = (ev(c, 1)-C*ev(a, 1))/16
    return A, H, C, d



def check(n, t, b, threshold, B):
    A, H, C, d = values(data(n, B), t)
    assert A > 0 and H > 0 and d < 0 and C < 0
    nu = F(3, 2)+4*b*b
    s = 5*n-1-C+nu
    assert s > nu > 1
    m2 = F(9, 8)
    ratio2 = 4*nu*d*d/(s*s*t*t*H*H*m2)
    assert ratio2 > threshold**2
    print("100 PASS. n =", n, "b =", b, "all-output lower bound >", threshold)


if __name__ == "__main__":
    B = auxiliary()
    for k, b, bound in [(3, 13, "0.5025"), (10, 142, "0.514"),
                        (32, 1455, "0.514099"), (100, 14205, "0.51410012")]:
        check(k**4, F(67553, 100000*k), b, F(bound), B)
