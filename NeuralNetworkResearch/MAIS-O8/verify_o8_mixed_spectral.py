"""Spectral and algebraic checks for MIXED-SPECTRAL-ESTIMATES."""
from itertools import product
import mpmath as mp
import sympy as sp


def jets():
    # Retain Q while differentiating the pair at eta=0.
    eta, q, c, r, s, a, b, x, y, z = sp.symbols("eta q c r s a b x y z")
    G = sp.zeros(6)
    G[0, 0], G[1, 1], G[0, 1], G[1, 0] = -q, -r, -c, -c
    G[0, 2] = G[2, 0] = -eta*a
    G[1, 3] = G[3, 1] = -eta*b
    I = sp.eye(6)
    J, W = sp.zeros(6), sp.zeros(6)
    J[1, 4] = J[4, 1] = 1
    W[0, 5] = W[5, 0] = 1
    A = I+G
    # First order inverse of the incoming coordinate change is sufficient.
    M = (I-eta*(x+y+z)*J)*(A+eta*(z*J-s*W))*(A+eta*(y*J+s*W))*(I+eta*x*J)
    E = M-A**2
    assert E.subs(eta, 0).applyfunc(sp.expand) == sp.zeros(6)
    F = E.diff(eta).subs(eta, 0).applyfunc(sp.expand)
    assert F[2:4, :] == sp.zeros(2, 6)
    assert F[:, 2:4] == sp.zeros(6, 2)
    assert F[4:, 2:] == sp.zeros(2, 4)
    assert F[5, 0] == s*q and F[5, 1] == s*c
    assert F.subs({q: 0, r: 0, c: 0}) == sp.zeros(6)


def scales():
    counts = [0]*4
    for e, a, b in product((32, 72, 136), (2, 6, 10, 18), (-80, -20, -7, -3, 0, 3, 7, 20, 80)):
        eta = mp.mpf(2)**(-e)
        theta = mp.mpf(2)**(-a)
        h = mp.mpf(2)**(-b)
        Q = mp.matrix([[1184, 4273*h], [4273*h, 19803*h*h]])
        Q *= theta/max(mp.eigsy(Q, eigvals_only=True))
        sigma = min(mp.eigsy(Q, eigvals_only=True))
        G = mp.zeros(4)
        G[:2, :2] = -Q
        G[0, 2] = G[2, 0] = -eta*mp.sqrt(mp.mpf(517)/2)/500
        G[1, 3] = G[3, 1] = -eta*mp.sqrt(mp.mpf(2090)/3)/500
        values, bases = mp.eigsy(G)
        q = 1+mp.mpf("0.0001")*eta**2/theta
        for i in range(4):
            u = bases[:2, i]
            m = abs(values[i])
            assert m > mp.mpf(".0002")*eta**2/theta
            assert mp.norm(u)/m <= 50/eta
            assert mp.norm(u)**2/m <= 50/(eta+sigma)
            assert mp.norm(Q*u)*mp.norm(u)/m <= 10
            assert mp.norm(Q*u)/m <= 200*theta/eta
            assert abs(mp.fdot(u, Q*u)-values[i]*(1-2*mp.norm(u)**2)) < mp.sqrt(mp.eps)
            if b <= 0:
                ell = mp.norm(Q*u)+theta*abs(u[1])
                assert ell**2 <= 30*theta*m
                counts[3] += 1
            mult = (1+values[i])**2
            ratio = mult/q if values[i] < 0 else q/mult
            assert 0 < ratio < 1 and m/(1-ratio) <= 4
            counts[0] += 1
        counts[1 if theta**3 <= mp.mpf(".01")*(eta+sigma) else 2] += 1
    return counts


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    mp.mp.dps = 145
    jets()
    print("exact pair terms pass")
    print("modes, sample points inside/outside cubic test, second-dominant modes", scales())
