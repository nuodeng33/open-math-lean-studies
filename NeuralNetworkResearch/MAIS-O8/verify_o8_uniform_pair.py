"""Finite algebra for UNIFORM-TWO-BOUNDED-ROWS.md, with rational arithmetic.

The inputs probe weak coupling, nearly equal rates and imbalanced positive
coordinates. They are not claimed to be orbits of the original network.
"""
from fractions import Fraction as Q
from itertools import product


def mv(a, x):
    return tuple(sum(r*s for r,s in zip(row,x,strict=True)) for row in a)


def mm(a, b):
    return tuple(zip(*(mv(a,x) for x in zip(*b)),strict=True))


def eye(n):
    return tuple(tuple(Q(i==j) for j in range(n)) for i in range(n))


def add(a,b,scale=1):
    return tuple(tuple(x+scale*y for x,y in zip(r,s,strict=True))
                 for r,s in zip(a,b,strict=True))


def transpose(a):
    return tuple(zip(*a,strict=True))


def comparisons():
    seen = 0
    for power,sign,theta,delta in product((4,10,20,50,120),(-1,1),
                                         (Q(1,64),Q(1,512)),(0,Q(1,2))):
        c = Q(1,2**power)
        d1,d2 = 2+delta,2-delta
        k1,k2 = c,Q(9,8)*c
        prev = [None]*3
        eps = Q(1,8192)
        for z in sorted({c, 2*c, Q(1,4), Q(1,2), Q(1),
                         1+c, Q(2), Q(4), 1/(2*c), 1/c}):
            h1 = d1+sign*k1*z
            h2 = d2+sign*k2/z
            ratios = []
            for j,s in enumerate((-1,0,1)):
                val = z*(1-theta*h2+s*theta*eps)/(1-theta*h1-s*theta*eps)
                assert val > 0 and (prev[j] is None or prev[j] < val)
                prev[j] = val
                if abs(h1-h2)>3*eps:
                    assert (val-z)*(h1-h2)>0
                ratios.append(val)
            assert ratios[0] < ratios[1] < ratios[2]
            # Both h values bracket the common value. Check the squared
            # characteristic polynomial without extracting an irrational root.
            def poly(x):
                return (x-d1)*(x-d2)-k1*k2
            assert poly(h1)*poly(h2) <= 0
            seen += 1
    print("Ratio comparisons and characteristic brackets:",seen)


def paired():
    count = 0
    for power,sign,diag in product((4,12,40,100),(-1,1),(Q(1), Q(3,2))):
        c = Q(1,2**power)
        eta = Q(1,2**14)
        base = ((-1,-1,-sign*c,0),(-1,0,0,0),
                (-sign*c,0,-diag,-1),(0,0,-1,0))
        p = add(eye(4),base,eta)
        a = b = (-eta/4,Q(0),Q(0),Q(0))
        d = Q(1)
        f = eta/4
        for j in range(6):
            theta = (1<<j)*eta
            assert p == transpose(p)
            assert b == tuple((-1)**j*x for x in a)
            assert max(map(abs,b[:2]))<=f
            assert max(map(abs,b[2:]))<=c*f
            assert abs(p[0][2]+sign*c*theta) <= 16*c*theta**2
            assert abs(1-d)<=4*theta*eta
            matrices = []
            for orient in (1,-1):
                matrices.append(tuple(row+(orient*t,) for row,t in zip(p,a,strict=True))
                                +(tuple(orient*t for t in b)+(d,),))
            u = mm(matrices[1],matrices[0])
            diff = add(p,eye(4),-d)
            newb = tuple(-x for x in mv(diff,b))
            newa = mv(diff,a)
            newp = add(mm(p,p),tuple(tuple(x*y for y in b) for x in a),-1)
            newd = d*d-sum(x*y for x,y in zip(a,b,strict=True))
            assert u == tuple(row+(x,) for row,x in zip(newp,newa,strict=True))+(newb+(newd,),)
            for r in (2*c, Q(1), Q(1,2)/c):
                y = (1,Q(3,4),r,r*Q(3,4))
                translation = -sum(x*z for x,z in zip(b,y,strict=True))
                py = mv(p,y)
                next_translation = -sum(x*z for x,z in zip(newb,y,strict=True))
                assert next_translation == d*translation+sum(x*z for x,z in zip(b,py,strict=True))
                # Test the weighted error in (10), not a mode hypothesis on y.
                ell = 1-theta
                err = [abs(z-ell*v) for v,z in zip(y,py,strict=True)]
                rel = max(max(err[:2]),max(err[2:])/r)
                assert abs(next_translation-(d-ell)*translation)<=4*f*rel
                count += 1
            a,b,p,d = newa,newb,newp,newd
            f *= 8*theta
    print("Weighted product and moving translation checks:",count)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    comparisons()
    paired()
