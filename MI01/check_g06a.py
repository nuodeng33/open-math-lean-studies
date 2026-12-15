"""Exact derivative obstruction for G06, equation (5); no claim about MI-01.
Run python3 -I MI01/check_g06a.py, using only the standard library.
"""
from fractions import Fraction as F


def tr(a):
    return tuple(zip(*a))


def mul(a, *args):
    for b in args:
        cols = tr(b)
        a = tuple(tuple(sum(x*y for x, y in zip(row, col, strict=True))
                        for col in cols) for row in a)
    return a


def add(*args):
    return tuple(tuple(map(sum, zip(*rows, strict=True)))
                 for rows in zip(*args, strict=True))


def neg(a):
    return tuple(tuple(-x for x in row) for row in a)


def det(a):
    if len(a) == 1:
        return a[0][0]
    return sum((-1)**j * x * det(tuple(r[:j]+r[j+1:] for r in a[1:]))
               for j, x in enumerate(a[0]))


def posdef(a):
    assert a == tr(a)
    return all(det(tuple(r[:i] for r in a[:i])) > 0
               for i in range(1, len(a)+1))


def power4(a):
    return mul(a, a, a, a)


def derivative4(a, b):
    return add(*(mul(*([a]*j+[b]+[a]*(3-j))) for j in range(4)))


def triple(a):
    assert a == tr(a)
    return a[0][0], a[0][1], a[1][1]


def sym(x, y, z):
    return ((x, y), (y, z))


U = sym(1, 0, 10)
V = sym(10, 0, 10)
W = sym(F(1, 100), 0, 1)
L = sym(F(8, 9), F(7, 300), F(7, 10000))
K = mul(L, W)
X = add(U, neg(L))
Y = add(V, neg(mul(tr(W), L, W)))
Z = tuple(a+b for a, b in zip(X+tr(K), K+Y, strict=True))
assert posdef(L) and posdef(Z) and det(K) != 0
assert add(X, L) == U and add(Y, mul(tr(K), W)) == V
rhs = mul(K, power4(V), tr(K))
assert mul(L, power4(U), L) == rhs


def jac(d):
    return add(mul(d, power4(U), L),
               mul(L, derivative4(U, d), L),
               mul(L, power4(U), d),
               mul(K, derivative4(V, mul(tr(W), d, W)), tr(K)))


basis = sym(1, 0, 0), sym(0, 1, 0), sym(0, 0, 1)
cols = tuple(triple(jac(b)) for b in basis)
d0 = det(cols)
assert d0 != 0
E = sym(*(det(cols[:i]+(triple(rhs),)+cols[i+1:])/d0 for i in range(3)))
assert jac(E) == rhs
assert det(E) == F(-135192445780169257194968750,
                   401391492270670067558722266919761)
print("L,Z positive definite; det K and det Jacobian nonzero")
print("Both residuals zero; det L'(1) =", det(E), "< 0")
