"""Finite algebra for the leftmost residual and initial-cap theorems.

These checks use geometry and bounds, without inferring asymptotics
or an actual numerical step threshold from sample trajectories.
"""
from fractions import Fraction as Q
from random import Random
from math import exp, sqrt, erfc
from verify_o8_quiet_stretches import dot, grid


def slopes():
    checked = companions = 0
    rng = Random(80426)
    for L in range(4,65):
        J = 2*L-1
        M = Q(3*(2*L+1),2)
        k = 1/(4*(Q(1,J)+Q(J,2)))
        eta = k/(4*J*M)
        assert k-J*eta*M > k*(1+L*eta*M)/2
        for _,p,c in grid(L,False):
            if c > p:
                assert 1 <= p+c <= J and c-p >= 1
                assert p+c < J or (p,c) == (L-1,L)
                # W >= -K, K = 1; and W <= -K for the other extreme.
                assert -(p+c-1) >= -J
                if (p,c) != (L-1,L):
                    assert J-p-c >= 1
            else:
                assert J-p-c >= 0
                assert (Q(1,J)+Q(p+c,2))*k <= Q(1,4)
            checked += 1
        if L in (4,5,6,9,15):
            data = grid(L,False)
            for _ in range(600):
                u = tuple(rng.randrange(-3*L,3*L+1) for j in range(3))
                if dot(u,(1,(L+1)//2,0))<=0:
                    continue
                if any(dot(u,x)>0 for x in data if x[1]>x[2]):
                    continue
                maximum = max(dot(u,x) for x in data)
                if maximum>0:
                    assert u[1]<0 and u[2]<0
                    assert maximum == dot(u,(1,0,1))
                    companions += 1
    assert companions
    print("Training slope inequalities",checked,"positive-probe companions",companions)


def caps():
    for d in (Q(1,64),Q(1),Q(25)):
        for C in (1,256,2**40):
            H = 3*(d+1)
            K = 8*C
            assert (K*H/C-d)**2 > 4*H**2+1
            assert K*H/C-d>0 and d<H
    print("Exit constants: 9")


def tails():
    # Verify the derivative identity -d/dx [exp(-x) p(x)] = exp(-x) x^3/6.
    coeff = [Q(1),Q(1),Q(1,2),Q(1,6),Q(0)]
    assert [coeff[j]-(j+1)*coeff[j+1] for j in range(4)] == [0,0,0,Q(1,6)]
    for L in (4,5,6):
        v = [(0,1),(L,1),(L,L-1),(L-1,L),(0,L)]
        prev = 1
        for d in (1,10,25,50,75,100):
            p = exp(-d*d/2)
            x = d*d/(2*(2*L+1)**2)
            a = exp(-x)*(1+x+x*x/2+x**3/6)
            b = p+(1-p)*min(1,sum(erfc(d/sqrt(2*(1+j*j+k*k))) for j,k in v))
            assert 0 <= min(a,b) <= prev
            prev = min(a,b)
    print("Chi-square derivative and 18 Gaussian cap bounds")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    slopes()
    caps()
    tails()
