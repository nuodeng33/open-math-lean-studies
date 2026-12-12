"""Finite spectral and series checks for MIXED-GROWING-SCALES."""
from itertools import product
import mpmath as mp
import sympy as sp


def positive_space():
    count = 0
    for j, r, s in product((24, 36, 60, 90), (-60, -12, 0, 12, 60),
                           (mp.mpf("0.55"), mp.mpf("0.7"), mp.mpf("0.8"))):
        eta = mp.mpf(2)**(-j)
        h1, h2 = mp.mpf(2)**r, mp.mpf(1)
        Q = mp.matrix([[1184*h1*h1, 4273*h1*h2],
                       [4273*h1*h2, 19803*h2*h2]])
        theta = eta**s
        Q *= theta/max(mp.eigsy(Q, eigvals_only=True))
        G = mp.zeros(4)
        G[:2, :2] = -Q
        b1, b2 = mp.sqrt(mp.mpf(517)/2)/500, mp.sqrt(mp.mpf(2090)/3)/500
        G[0,2] = G[2,0] = -eta*b1
        G[1,3] = G[3,1] = -eta*b2
        values, V = mp.eigsy(G)
        d = -values[0]
        assert theta <= d <= theta+eta**2*b2**2/theta
        assert values[1] < 0 < values[2]
        assert values[2]**2+theta*values[2] >= (b1*eta)**2-mp.eps**mp.mpf(".75")
        least = min(mp.svd(V[2:4, 2:4], compute_uv=False))
        assert least**2 >= mp.mpf(".5")-mp.sqrt(mp.eps)
        x, y = abs(V[0, 0]), abs(V[1, 0])
        assert mp.mpf("0.04") <= (x/y)/(h1/h2) <= 5
        count += 1
    return count


def pair():
    # First-order terms in eta, keeping free symbolic Q.
    t, u, v, z, q, a, b, x, y = sp.symbols("t u v z q a b x y")
    G = sp.zeros(6)
    G[0,0], G[0,1], G[1,0], G[1,1] = -u, -v, -v, -z
    G[0,2] = G[2,0] = -t*a
    G[1,3] = G[3,1] = -t*b
    J, W = sp.zeros(6), sp.zeros(6)
    J[1,4] = J[4,1] = 1
    W[0,5] = W[5,0] = 1
    I = sp.eye(6)
    P = (I-t*(q+x+y)*J)*(I+G+t*(y*J-W))*(I+G+t*(x*J+W))*(I+t*q*J)
    error = P-(I+G)**2
    assert error.subs(t, 0).applyfunc(sp.expand) == sp.zeros(6)
    assert error.diff(t).subs({t:0,u:0,v:0,z:0}) == sp.zeros(6)


def rate():
    n = 0
    for k, a in product((16, 32, 64, 128), (1, 100)):
        d = mp.mpf(2)**(-k)
        lam = 2*d-d/(4*mp.log(1/d))
        rho = 1-d+a*d**2
        h = d/(100*mp.log(1/d)**2)
        assert 2*lam+4*mp.log(rho)+h*mp.log(2*mp.e/h) < 0
        n += 1
    return n


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    mp.mp.dps = 130
    pair()
    print("oriented pair terms pass")
    print("spectral checks", positive_space())
    print("strict volume slacks", rate())
