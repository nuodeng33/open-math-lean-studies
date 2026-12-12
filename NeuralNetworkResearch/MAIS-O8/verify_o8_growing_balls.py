"""Finite arithmetic checks for GROWING-GAUSSIAN-BALLS.md."""
from fractions import Fraction as Q
from itertools import product


def length_thresholds():
    total = 0
    for B, j in product([9, 11, 13, 65], [1, 2, 4, 16, 64, 128]):
        d, rho, B1 = Q(1, 2**j), Q(1, 2*B), 2*B
        xi = min(rho/16, rho*rho/(16*B1))
        assert (rho-2*xi)*(rho-2*xi-rho/8)-2*B1*xi >= rho*rho/4
        a0 = xi/(10*B**3)
        C, D = Q(0), Q(0)
        for k in [1, 2, 3]:
            delta = rho*rho/32
            C = (B1+1)*max(4*B1/(a0*d), 2*C/(delta*d*d*a0))
            D = (B1+1)*max(4*B1/a0, 2*D/(delta*a0))
            assert C <= D*d**(1-2*k)
            total += 1
        c = rho*rho*(Q(1,4)-Q(3,32))
        T = 2*D/c*d**-7
        assert c*d*d*T-C >= c*d*d*T/2
    return total


def rectangle():
    total = 0
    for r, l in product((Q(i, 512) for i in range(513)), (Q(1, 2**i) for i in (5, 7, 12, 20))):
        h = max(r, Q(1, 4))
        a = h+l
        u2 = 1-2*r*r+(h+2*l)**2+l
        assert h*h*(1-2*r*r+h*h) <= Q(1, 4)
        assert a>r and u2>1-r*r
        assert (a+l/2)**2+1-2*r*r+l < u2
        assert u2 < (2-l/2)**2 and 2 < 8*a
        total += 1
    return total


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("rank thresholds", length_thresholds())
    print("rectangles", rectangle())
    p = [Q(1), Q(1), Q(1,2), Q(1,6), Q(0)]
    assert [p[j]-(j+1)*p[j+1] for j in range(4)] == [0,0,0,Q(1,6)]
