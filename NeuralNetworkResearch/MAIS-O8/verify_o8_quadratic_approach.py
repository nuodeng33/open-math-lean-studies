"""Checks for MIXED-QUADRATIC-APPROACH. No orbit existence assumption."""
from itertools import product

import mpmath as mp
import sympy as sp

from verify_o8_complementary_blocks import tangent
from verify_o8_double_odd import jets


def pairs():
    # The time unit in tangent is eta times epsilon/50.
    I = sp.eye(6)
    G = tangent(0, 0)
    J = tangent(0, 1)-G
    R = sp.diag(1, 1, 1, 1, 1, -1)
    total = 0
    for a, b in product((-1, 2), repeat=2):
        L, H = tangent(1, a), tangent(-1, b)
        L2, H2 = tangent(-1, a), tangent(1, b)
        assert L+H == 2*G+(a+b)*J
        assert R*(L2+H2)*R == L+H
        assert R*H2*L2*R == H*L
        for x in (-6, 0, 3, 6):
            assert L+H-(x+a+b)*J+x*J == 2*G
            total += 1
    return total


def resets():
    # Use both endpoint errors for the positive return comparison.
    total = 0
    for j, ratio in product((8, 12, 16, 20, 24, 30), (0, .1, .5)):
        p = mp.mpf(2)**(-j)
        k = (1-2*mp.mpf(ratio)**2/9)/3
        center = mp.log(1/(3*(1-k/3)*p))/(3*p)
        for a, b, c in product((-1, 1), repeat=3):
            # z'=(1+3p+ap^2)z-kp^2+bp^3, z0=p+cp^2.
            growth = 1+3*p+a*p*p
            fixed = (k*p*p-b*p**3)/(growth-1)
            z0 = p+c*p*p
            n = mp.ceil(mp.log((mp.mpf(1)/3-fixed)/(z0-fixed))/mp.log(growth))
            assert abs(n-center) <= 3*(1+mp.log(1/p))
            assert z0-fixed >= p/2
            total += 1
    return total


def projection():
    total = 0
    for a, b, f in product((0, 1, 100), (0, 10, 1000), (0, 1)):
        Q = mp.matrix([[a, f*mp.sqrt(a*b)], [f*mp.sqrt(a*b), b]])
        G = mp.zeros(4)
        G[:2, :2] = -Q
        G[0,2] = G[2,0] = -mp.sqrt(mp.mpf(517)/2)
        G[1,3] = G[3,1] = -mp.sqrt(mp.mpf(2090)/3)
        eig, V = mp.eigsy(G)
        assert eig[1] < 0 < eig[2]
        assert abs(mp.det(V[2:4, 2:4])) > mp.mpf("0.01")
        total += 1
    return total


def rates():
    total = 0
    for j in (128, 200, 320, 512):
        p = mp.mpf(2)**(-j)
        logp = mp.log(1/p)
        lower = mp.floor((mp.log(1/(3*p))-10*p)/(3*p+10*p*p))
        rate = p*mp.mpf(9)/8
        factor = mp.exp(-3*rate*lower)/(-mp.expm1(-3*rate))
        assert factor*(2+mp.ceil(8*(1+logp))) < 1
        h = p/(20*logp)
        assert 2*rate+h*mp.log(2*mp.e/h)+4*mp.log1p(-p+10*p*p) < 0
        total += 1
    return total


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    mp.mp.dps = 225
    jets()
    print("oriented pair and coordinate checks", pairs())
    print("post-backward counts", resets())
    print("positive projections", projection())
    print("rate and area estimates", rates())
