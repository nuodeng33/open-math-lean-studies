"""Exact coupled correction, product and word-cost identities for O8."""
from fractions import Fraction
from itertools import product

import sympy as sp

from verify_o8_positive_decision import TABLE
from verify_o8_bounded_offsets import dot, n2

Q = sp.Rational


def corrections():
    n = 0
    t = sp.Symbol("t")
    L = sp.Matrix([[-3,-2,-1,0],[-2,-5,0,-2],[-1,0,0,0],[0,-2,0,0]])
    I = sp.eye(4)
    for p,q in ((1,10),(1,2),(2,3),(9,10),(1,18)):
        for first, second in product((0,1), repeat=2):
            alphas = (Q(p,q),Q(17,18))
            X = tuple(Q(1 if s else -1,7) for s in (first,second))
            c = tuple(a-s for a,s in zip(alphas,(first,second)))
            def phi(i,x):
                return (x*x-(2*alphas[i]-1)*x)/2
            D = lambda vals: sp.diag(vals[0],3*vals[1],0,0)
            P = D([x*y for x,y in zip(X,c)])
            F = D([phi(i,X[i]) for i in range(2)])
            G = D([phi(i,X[i]+c[i]) for i in range(2)])
            C = D([-a*(1-a)/2 for a in alphas])
            Delt = (I-t*t*G)*(I+t*L+t*t*P)-(I+t*L+t*t*C)*(I-t*t*F)
            for entry in Delt:
                assert all(entry.expand().coeff(t,j)==0 for j in range(3))
            n += 1
    print("Coupled second-order cancellations",n)


def products():
    B = sp.diag(1,2)
    f = sp.Matrix([1,0,0,0])
    total = 0
    for r in (1,-1,2,-2):
        C = sp.Matrix([[1,r],[r,4]])
        L = (-C).row_join(-B).col_join((-B).row_join(sp.zeros(2)))
        t = Q(1,2**16)
        M = sp.eye(4)+t*L
        a = b = -t*f/5
        d = 1
        for i in range(6):
            assert M == M.T
            assert a == (-1)**i*b
            def full(s):
                return M.row_join(s*a).col_join((s*b.T).row_join(sp.Matrix([[d]])))
            check = full(-1)*full(1)
            M,a,b,d = (M*M-a*b.T,(M-d*sp.eye(4))*a,
                       (d*sp.eye(4)-M)*b,d*d-(b.T*a)[0])
            assert full(1) == check and b != sp.zeros(4,1)
            total += 1
    print("Exact dyadic block products",total)


def geometry():
    tests = 0
    for L, table in TABLE.items():
        for (p,c),(u,g,alpha) in table.items():
            X = (1,p,c)
            w2 = n2(g)-n2(X)*alpha**2
            assert w2 > 4*n2(X)
            assert dot(u,(1,(L+1)//2,0)) > 0 and dot(X,u) == 0
            assert dot(X,g) == alpha*n2(X)
            center = abs(2*alpha.numerator-alpha.denominator)
            assert (center > 1) == (L!=5)
            tests += 1
    for s in range(1,101):
        for b in range(s+1):
            for a in range(min(1,b)+1):
                if a == 1 and b == s:
                    continue
                eps = Fraction(1,4*s)
                assert b+a+b*eps < s+b
    print("All projected gradients",tests,"and physical-time volume slack through 100 units")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    geometry()
    corrections()
    products()
    print("PASS")
