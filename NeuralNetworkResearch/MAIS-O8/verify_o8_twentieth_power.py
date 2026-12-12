"""CUBIC-LAG and TWENTIETH-POWER-READOUT finite checks."""
from collections import Counter
from fractions import Fraction as F
from math import sqrt
from itertools import product
from verify_o8_lagged_gain import dot, vecdiff, trajectory, ordinary_rows
from verify_o8_polynomial_readout import chains

stats = Counter()


def directional():
    for width, L, eps in product((1, 2, 5), (4, 5, 6), (.02, .8)):
        rows = ordinary_rows(L, eps)
        B = 2*L+1
        for scale, eta in ((.04, .02), (1, .003), (14, .0005)):
            pts = list(trajectory(rows, width, scale, eta))
            E = 0
            Q = 0
            H = 1
            for a, z, _, b, _, g, _ in pts:
                H = max(H, sqrt(dot(a, a)))
                Q += dot(g, g)
                E += sum((aj*sum(p for p, row in zip(b, z) if row[j]))**2
                         for j, aj in enumerate(a))
            for r in range(1, len(pts)):
                total = 0
                for start, end in zip(pts, pts[r:]):
                    a, z, m, b, _, g, _ = start
                    c, v, t, p, _, f, _ = end
                    J = dot(vecdiff(b, p), vecdiff(t, m))
                    root = sum((sqrt(u)-sqrt(w))**2 for u, w in zip(b, p))
                    assert J >= 4*root-1e-8
                    total += J
                    stats["two-time tests"] += 1
                    stats["different masks"] += any((x > 0) != (y > 0)
                        for prev, cur in zip(z, v) for x, y in zip(prev, cur))
                assert total <= 1e-7+20*B**4*(eta*r*Q+(eta*H*r)**2*(E+Q))
                stats["sums over starts"] += 1


def primitive(t):
    # Integral of x times the trapezoid, extended to an odd primitive.
    if t < 0:
        return -primitive(-t)
    if t <= F(1, 4):
        return 0
    if t <= F(1, 2):
        f = lambda z: F(4, 3)*z**3-z*z/2
        return f(t)-f(F(1, 4))
    if t <= 1:
        return primitive(F(1, 2))+(t*t-F(1, 4))/2
    v = min(F(2), t)
    return primitive(F(1))+(v**2-v**3/3)-F(2, 3)


def cutoff():
    for a, b in product(range(-32, 33), repeat=2):
        x, y = F(a, 12), F(b, 12)
        u = abs(x)
        deriv = u*max(0, min(1, 4*u-1, 2-u))
        assert abs(primitive(y)-primitive(x)-deriv*(y-x)) <= 2*(y-x)**2
        stats["annulus primitives"] += 1


def powers():
    for H, lam, K, eps in product((1, 2, 23, 10**20), (1, 10, 10**4),
                                   (12, 10**5), (F(1, 100), F(1, 5000))):
        xi = eps/H**2
        N = K*H**6
        gamma = eps/H**4
        eta = eps**2/(lam*K**3*H**20)
        assert eta*H**2*N**3 <= eps**2
        assert eta*N <= eps*gamma and eta*N*N <= 1
        assert eta*lam*H**4 <= eps
        assert eta*H**2 <= F(1, N)
        assert eta <= xi/H**2
        assert H**2*xi == eps and H**2/xi == H**4/eps
        assert F(H**6, N) == F(1, K)
        # Trial prices G <= 1/(lam H^4), Q <= lam H^2.
        G, Q = F(1, lam*H**4), F(lam*H**2)
        assert H**2*G+Q/(lam*H**4)+eta*Q <= F(3, H**2)
        assert Q/lam+lam*G <= 2*H**2
        assert H**2/G == lam*H**6 and H**2/Q == F(1, lam)
        assert eta*H**8 <= H**4
        stats["power checks"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    cutoff()
    directional()
    powers()
    chains()
    assert stats["different masks"]
    print(dict(stats))
