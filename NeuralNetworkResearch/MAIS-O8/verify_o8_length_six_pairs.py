"""Exact arithmetic for L6-SIX-SEVENTHS.md and L6-NINE-TENTHS.md."""
from fractions import Fraction as Q
from itertools import product


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def table(e, unit, ray, P, Z):
    points = [(1, p, c) for p in range(7) for c in range(1, 7) if p != c]
    assert {x for x in points if not dot(x, ray)} == {P, Z}
    assert P[2] > P[1] and Z[2] < Z[1]
    assert dot((1, 3, 0), ray) >= 0

    def weight(x):
        return (e/36+(1-e)/6*(x[2] == 6))/(2*unit)

    assert sum(weight(x) for x in points)*2*unit == 1
    out = {}
    for i, j in product(range(2), repeat=2):
        active = [x for x in points if dot(x, ray) > 0 or
                  (x == P and i) or (x == Z and j)]
        g = tuple(sum(weight(x)*(1 if x[2] > x[1] else -1)*x[k]
                      for x in active) for k in range(3))
        assert dot(g, ray) == 0
        out[i, j] = g
    return out


def check_six_sevenths():
    P, Z = (1, 1, 6), (1, 6, 4)
    T = table(Q(6, 7), Q(1, 504), (32, -2, -5), P, Z)
    rows = [T[0, 1], T[0, 0], T[1, 1], T[1, 0]]
    for (i, j), g in T.items():
        assert g == tuple((72+12*i)*x-(54+6*j)*y for x, y in zip(P, Z))
    assert [(dot(P, g), -dot(Z, g), dot(g, g)) for g in rows] == [
        (876, 948, 119952), (1062, 630, 110484),
        (1332, 576, 146448), (1518, 258, 141444)]
    for i, j in ((2, 3), (0, 2), (1, 3), (0, 3)):
        x, y = rows[i], rows[j]
        assert dot(x, x)*dot(y, y) > dot(x, y)**2
    h = eta/504
    assert min(dot(g, g) for g in rows) == 2*55242
    assert 1332 > 1518*Q('0.821')
    assert Q(1062, 1332) < Q('0.81')
    assert 84*1062*h*h+2*err < Q('0.09')
    assert spread(Q('0.34')) < Q('0.002')*qmin
    assert 5*Q('0.66')**4*Q('1.002')**6 < Q('0.998')**2
    assert 54*630 == 34020 and 72*1062*h*h < Q('0.01')
    assert 876*Q('1.01') < 1062 and 258 < 948*Q('0.66')
    assert Q('0.99')-err-Q('0.01')*Q('1.01') > Q('0.97')
    assert 54*948*Q('1.01')/Q('0.97') < 54000 < 55242
    assert 110484-2*54000-54000**2*h*h > 0
    assert 630-258*Q('1.01') > 0


def check_nine_tenths():
    P, Z = (1, 3, 6), (1, 6, 5)
    T = table(Q(9, 10), Q(1, 240), (21, -1, -3), P, Z)
    K = tuple(47*x-219*y for x, y in zip(P, Z))
    assert max(K) < 0
    for (i, j), g in T.items():
        assert g == tuple((75+5*i)*x-(57+3*j)*y for x, y in zip(P, Z))
    assert [(dot(P, g), dot(Z, g), dot(K, g)) for g in T.values()] == [
        (657, 141, 0), (510, -45, 33825),
        (887, 386, -42845), (740, 200, -9020)]
    assert dot(T[1, 0], T[1, 1]) > 0
    assert Q(657, 740) < Q('0.89') and Q(47, 219) < Q(75, 60)
    assert 141 < 200*Q('0.74') and 510 < 740*Q('0.74')
    assert spread(Q('0.25')) < Q('0.001')*qmin
    assert 2*Q('0.75')**4*Q('1.01')**6 < Q('0.99')**2


eta = Q(1, 512*13**3)
qmin = Q(1, 256*36)
err = Q(1, 10**8)


def spread(kappa):
    return err*(1+2/kappa)


if __name__ == "__main__":
    assert eta**2*13**2 < err and spread(Q('0.01')) < Q('0.00001')
    check_six_sevenths()
    check_nine_tenths()
    print("L=6, diversities 6/7 and 9/10: 8 masks, projections and bounds PASS")
