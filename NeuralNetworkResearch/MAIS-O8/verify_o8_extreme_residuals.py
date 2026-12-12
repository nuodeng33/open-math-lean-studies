"""Exact geometry and finite logistic checks for TWO-EXTREME-RESIDUALS.md."""
from fractions import Fraction as F
from random import Random
from math import log, exp


def geometry():
    tested = 0
    for L in range(4, 65):
        J = 2*L-1
        for p in range(L+1):
            for c in range(1, L+1):
                if p == c:
                    continue
                y = 1 if c>p else -1
                l, d = p+c, c-p
                assert 1<=l<=J
                assert y*(2-d-l) == 2*y*(1-c)
                if y<0:
                    assert y*(l-J)>=0 and y*(1-c)>=0
                else:
                    assert 1<=d<=l
                    assert (l==J) == ((p,c)==(L-1,L))
                    assert (l==1) == ((p,c)==(0,1))
                    # Nonnegative coefficient after the two completions.
                    assert 4*l*l-1-d*d >= 2*l*l
                tested += 1
    return tested


def increments():
    rng = Random(881)
    count = negative = 0
    for L in (4,5,6,9):
        for _ in range(2000):
            p = rng.randrange(L)
            c = rng.randrange(p+1,L+1)
            b,w,t = rng.randrange(-80,81),rng.randrange(-80,81),rng.randrange(1,100)
            l, d = p+c, c-p
            I = F(t*t,16)
            a2 = b*b+F(t*t+w*w,2)-I
            z = b+F(l*w+d*t,2)
            left = a2+F(w,l)*z
            right = ((b+F(w,2*l))**2 + F(t*t,4) +
                     (1-F(1+d*d,4*l*l))*w*w - I)
            assert left-right == F(1,4)*(t+F(d*w,l))**2
            assert left>=right>=3*I
            count += 1
            negative += int(w<0 and z>0)
    assert negative
    return count, negative


def comparisons():
    rng = Random(119)
    count = 0
    def log_residual(x):
        return -max(x,0.)-log(1+exp(-abs(x)))
    for L in (4,5,6):
        J = 2*L-1
        for _ in range(250):
            W, T = rng.uniform(-35,35), rng.uniform(12,400)
            b = max(-W/2,-J*W/2)-T/2+1+rng.random()*4
            smallest = b+min(W/2,J*W/2)+T/2
            for p in range(L):
                for c in range(p+1,L+1):
                    l, d = p+c,c-p
                    current = b+l*W/2+d*T/2
                    gap = (d-1)*T/2+(abs(W)/2 if 1<l<J else 0.)
                    assert current>=smallest+gap-1e-10
                    assert log_residual(current)-log_residual(smallest)<=log(2)-gap+1e-10
                    count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("grid checks", geometry())
    print("quiet coefficients, including negative slopes at positive gates", increments())
    print("residual comparisons", comparisons())
