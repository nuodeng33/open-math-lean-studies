"""Exact sign and boundary replay for U30--U32; not a proof of U33."""
from fractions import Fraction as F
from itertools import permutations
from math import prod


def determinant(rows):
    return sum((-1)**sum(x > y for i, x in enumerate(p) for y in p[i+1:])
               * prod(row[j] for row, j in zip(rows, p))
               for p in permutations(range(len(rows))))


def dd(knots, values):
    """Divided difference; nodes must be distinct, not necessarily sorted."""
    return sum(a/prod(x-y for y in knots if x != y)
               for x, a in zip(knots, values))


def ratio_checks():
    count = 0
    for t in ((1, 2, 3, 4), (2, 1, 3, 8), (11, 12, 13, 14)):
        t = tuple(map(F, t))
        for d in (F(1,7), F(1,2), F(8,9)):
            w = [d, 1-d]
            w.append(-sum((t[3]-u)*v for u,v in zip(t,w))/(t[3]-t[2]))
            w.append(-sum(w))
            def P(r):
                return sum(c*x**r for x,c in zip(t,w))
            def h(r):
                return P(r+1)/P(r)
            def e2(r):
                return h(r)*(h(r)-h(r+1))
            assert P(0) == P(1) == 0
            for k in (3, 4, 7, 11):
                high, mid = t[3], t[2]
                nu = (high**k-mid**k)/(high**(k-1)-mid**(k-1))
                rho2 = (nu-high)*(nu-mid)
                assert h(k) > nu and e2(k) > rho2+(h(k)-nu)**2
                assert e2(k) > e2(k+1) > 0
                assert prod(t)*P(-k-1)/P(-k) < h(k)**3
                count += 1
    return count


def sign_checks():
    count = 0
    for c, neg, pos in ((1, (1,2,3), (1,2,3,4,5)),
                        (-1, (1,2,3), (1,2,3,4,5)),
                        (-1, (1,2,3,4,5), (1,2,3)),
                        (-1, (1,2), (1,2,3,4)),
                        (-1, (1,2,3,4), (1,2))):
        z = tuple(-F(r) for r in neg) + tuple(map(F, pos))
        sign, d = (1, 3) if len(z) == 8 else (-1, 2)
        for k in (3, 4, 7):
            theta = tuple(8+x+c/x for x in z)
            assert all(t > 0 for t in theta)
            assert sign*dd(z, [x**d/t**k for x,t in zip(z,theta)]) > 0
            count += 1
    return count


def orientations():
    count = 0
    for k in (3, 4, 8):
        for v,w in ((F(1,2),F(2)), (F(3),F(7)), (F(5),F(6))):
            for t in ((1,2,3,4,5), (3,7,8,9,12), (10,11,12,13,14)):
                t = tuple(map(F,t))
                def g(u,x):
                    return ((x**-k-u**-k)/(x-u) if u != x
                            else -k*x**(-k-1))
                lines = [[F(1)]*5, t,
                         [g(v,x) for x in t], [g(w,x) for x in t]]
                for n in (3,4):
                    assert determinant([r[:n] for r in lines[:n]]) < 0
                assert determinant([*lines[:2], [x*x for x in t],
                                    [x**-k for x in t], lines[2]]) < 0
                count += 1
    # Retired U32 draft had R'_v positive. For k=3, v=t=1
    # evaluate by the exact quotient derivative g'''/f'''.
    f3, f4, f5 = map(F, (-60,360,-2520))
    assert ((f5/5)*f3-(f4/4)*f4)/f3**2 == -F(3,5)
    return count


if __name__ == '__main__':
    print('U30--U32 PASS:', ratio_checks(), 'power-ratio cases,',
          sign_checks(), 'mixed-sign divided differences,',
          orientations(), 'ordered-node determinant triples; R_prime=-3/5.')
