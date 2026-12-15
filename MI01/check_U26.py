"""MI-01 U26: rational-arithmetic replay of §§3–5, not the general proof."""
from fractions import Fraction as F
from itertools import permutations
from math import prod


def det(rows):
    return sum((-1)**sum(x > y for i,x in enumerate(p) for y in p[i+1:])
               * prod(row[j] for row,j in zip(rows,p))
               for p in permutations(range(len(rows))))


def data(t, k):
    def D(*exps):
        return det([[x**e for x in t] for e in exps])
    base = D(-k, 0, 1, k)
    h, j = (D(-k, 0, 1, k+i)/base for i in (1,2))
    d1, d2 = (D(0, 1, k, k+i)/base for i in (1,2))
    return h, j, d2/d1, d1/prod(t)**(k//2)


def secant(t, k, i, j):
    x, y = t[i], t[j]
    return ((y**(k+1)-x**(k+1))/(y**k-x**k),
            (x*y)**(k//2)*(y-x)/(y**k-x**k))


def replay(t, k):
    # Even k guarantees rational half-powers on arbitrary rational nodes.
    t = tuple(map(F, t))
    tt, kk = tuple(1/u for u in t), -k-2
    h,j,r,d = data(t,k)
    H,J,R,D = data(tt,kk)
    assert h*h>j and (h*r-j)*(H*R-J) != 0
    roots = []
    def polys(z):
        a = (d-h*z)/(d*(h*r-j))
        b = (D-H*z)/(D*(H*R-J))
        s, p = (1+j*a)/h, (1+J*b)/H
        q = 1+a*b-z*z
        return a,b,s,p,q,q*(q-s*p)+s*s*b+p*p*a-4*a*b
    for i0, j0, i1, j1 in ((0,1,2,3),(0,2,1,3),(0,3,1,2)):
        x,y = secant(t,k,i0,j0), secant(t,k,i1,j1)
        X,Y = secant(tt,kk,i0,j0), secant(tt,kk,i1,j1)
        for (l,w),(L,W) in ((x,X),(y,Y)):
            assert L == l/(l*l-w*w) and W == -w/(l*l-w*w)
        for (l,w),(m,v),(h0,j2,r0,d0) in ((x,y,(h,j,r,d)),(X,Y,(H,J,R,D))):
            assert l*m == h0*(l+m)-j2
            assert -w*v == d0*(l+m-r0)
        z = -x[1]*y[1]/(x[0]*y[0])
        roots.append(z)
        assert polys(z)[-1] == 0
    assert roots[0] < roots[1] < roots[2] < 0
    c = polys(F(0))[-1]/prod(-z for z in roots)
    assert c
    # (10) has degree at most four even before the Plücker cancellation.
    for z in map(F, range(5)):
        assert polys(z)[-1] == c*prod(z-r0 for r0 in roots)


if __name__ == '__main__':
    cases = 0
    for k in (4,6,8,12):
        for t in ((1,2,3,4), (1,2,4,8), (1,3,7,21),
                  (F(1,7), F(3,5), F(4,3), 11), (20,21,22,23)):
            replay(t,k)
            cases += 1
    print(f'U26 PASS: {cases} exact rational spectra; signed pairings and cubic factorization.')
