"""Finite return calculations for DOUBLE-ODD-RETURN.md."""
from fractions import Fraction as Q
import itertools
import mpmath as mp
import sympy as sp


def jets():
    # Coefficients through p^2 of the fractional linear step with K^2=g.
    z, g = sp.symbols("z g")
    p, n = -sp.Rational(1,3), sp.Rational(2,3)
    for seq, slope in [((p,n,p), 3*z), ((n,p,p), 3*z+1)]:
        a,b,c = z,0,0
        for h in seq:
            a,b,c = a+h,b+a+h,c+b+(a+h)*(1-g*h*a)
        assert sp.expand(a-z)==0 and sp.expand(b-slope)==0
        if seq[0]==p:
            assert sp.simplify(c.subs(z,0)+(1-2*g/9)/3)==0
    assert (1-2*Q(51,100)**2/9)/3>Q(31,100)
    assert (Q(706)-21*Q(2,3)**2)/21 == Q(2090,63)


def bounds():
    count = 0
    # Test all corner errors in a small closed interval around the affine case.
    for j, z0, noise in itertools.product((9,14,21,35),range(21),
                                          itertools.product((-1,1),repeat=3)):
        p = Q(1,2**j)
        z = Q(z0,60)
        x = z
        for c,s in zip((-1,2,-1),noise,strict=True):
            x = (x+Q(c,3))/(1-p)+s*p*p/100
        assert z+3*p*z-p*p/2-8*p*p*z <= x <= z+3*p*z-p*p/5+8*p*p*z
        count += 1
    return count


def rates():
    count = 0
    mp.mp.dps = 120
    for j,C in itertools.product((15,22,40,80,160,250), (1,10,100)):
        p = mp.mpf(2)**(-j)
        L = mp.log(1/p)
        n0 = mp.floor((mp.log(1/(3*p))-C*p)/(3*p+C*p*p))
        low,high = (2-1/(2*L))*p, (2-1/(4*L))*p
        sb = -1/mp.expm1(-3*low)
        sf = mp.exp(-low*3*n0)*sb
        assert n0>0 and (1+sb)*sf<1
        assert 2*high+4*mp.log1p(-p+C*p*p)+C*p*p<0
        count += 1
    return count


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    jets()
    print("Exact three-step coefficients and norm PASS")
    print("corner error blocks",bounds())
    print("weight and volume checks",rates())
