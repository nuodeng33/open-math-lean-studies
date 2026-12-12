"""Finite spectral and work checks for FINITE-WIDTH-CONTRACTIONS.md."""
from collections import Counter
from fractions import Fraction as Q
from random import Random
from mpmath import mp

rng = Random(641102)


def products():
    mp.dps = 60
    checks = Counter()
    tol = mp.mpf("1.e-35")
    for n in (3, 4, 6):
        for rank in (1, n-1, n):
            for _ in range(2):
                z = mp.matrix(n, rank)
                for i in range(n):
                    for j in range(rank):
                        z[i, j] = (int(i == j)+mp.mpf(rng.randrange(10))/100) * mp.mpf(10)**(-2*j)
                dt = mp.mpf(".25")
                x = start = mp.matrix([rng.random() for i in range(n)])
                length = mp.mpf(0)
                total = mp.mpf(0)
                for k in range(20):
                    b = [1+mp.mpf((j+k) % 3)/2000 for j in range(rank)]
                    c = z*mp.diag(b)*z.T
                    eig, vec = mp.eigsy(c)
                    assert eig[0] >= -tol and dt*eig[n-1] <= 1
                    for j in range(n-rank):
                        assert abs(eig[j]) < tol
                    if k:
                        rel = max(abs(a/d-1) for a, d in zip(b, old))
                        total += rel
                        for i in range(n-rank, n):
                            assert (1-rel)*lam[i]-tol <= eig[i] <= (1+rel)*lam[i]+tol
                            for j in range(n-rank, n):
                                if abs(lam[i]-eig[j]) < max(lam[i], eig[j])/3:
                                    continue
                                overlap = abs(mp.fdot(V[:, i], vec[:, j]))
                                assert overlap <= 4*rel+tol
                                checks["cross directions"] += 1
                    old, lam, V = b, eig, vec
                    y = x-dt*c*x
                    length += mp.norm(y-x)
                    assert mp.norm(y) <= mp.norm(x)+tol
                    x = y
                    checks["steps"] += 1
                assert total <= mp.mpf(1)/32 and length <= 2**(n+1)*n**2*mp.norm(start)
                checks["paths"] += 1
                checks["singular"] += rank < n
    print("planar extension", dict(checks))


def work():
    stats = Counter()
    for width in (3, 4, 8):
        for trial in range(200):
            H = Q(rng.choice((1, 5, 60)))
            h = 1/(4*width*H)
            a = [rng.choice((-H/width, -h, h, H/width, Q(0))) for _ in range(width)]
            gates = [[rng.choice((Q(0), h, H/3, H)) for j in a] for i in range(6)]
            cutoff = [rng.choice((H/10, h, h/2)) for j in a]
            signs = [rng.choice((-1, 1)) for i in gates]
            beta = [Q(1, 8+i) for i in range(len(gates))]
            work = E = P = Q(0)
            marked = set()
            for row, y, v in zip(gates, signs, beta):
                margin = sum(y*x*z for x, z in zip(a, row))
                P += v*(margin > 1)
                for j, (x, z, b) in enumerate(zip(a, row, cutoff)):
                    if abs(x) > h:
                        work += y*x*z*v
                    if z > 0:
                        E += abs(x)*b*v
                        if z >= b and margin <= 1:
                            marked.add(j)
            price = sum(a[j]**2 for j in marked)
            assert 3*P/4 <= work+E+4*width*H**2*price
            stats["rows"] += 1
            stats["marked with light"] += bool(marked) and bool(P)
            stats["threshold ties"] += any(abs(x) == h for x in a)
            stats["negative work"] += work < 0
    print("readout work", dict(stats))
    assert all(stats.values())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    products()
    work()
