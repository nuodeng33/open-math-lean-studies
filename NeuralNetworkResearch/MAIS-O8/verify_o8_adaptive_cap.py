"""Local accounting checks for ADAPTIVE-CAP-DRIFT.md."""
from math import exp, isclose, log1p
from random import Random
from fractions import Fraction as Q
from collections import Counter
from verify_o8_residual_clock import dot, norm2, shifted, residual_factor

rng = Random(32064764)


def dyadic():
    stats = Counter()
    for trial in range(140):
        N = 2**rng.randrange(7, 12)
        n = rng.randrange(1, 6*N)
        threshold = 512
        speeds = [rng.randrange(17) if rng.randrange(100) < 7 else 0 for _ in range(n)]
        if n > 100 and trial % 2:
            start = rng.randrange(n-100)
            speeds[start:start+100] = [16]*100
        masks = [rng.getrandbits(2) for _ in range(n)]
        speeds += [0]*(-n % N)
        totals = [0]
        for x in speeds:
            totals.append(totals[-1]+x)
        p = len(speeds)

        def mass(a, b):
            return totals[min(p, max(0, b))]-totals[min(p, max(0, a))]

        leaves = []

        def split(a, d):
            if any(mass(a+j*d, a+(j+1)*d) > threshold for j in (-1, 0, 1)):
                assert d >= 2
                split(a, d//2)
                split(a+d//2, d//2)
            else:
                leaves.append((a, d))

        for i in range(0, p, N):
            split(i, N)
        assert sum(d for a, d in leaves) == p
        assert all(max(u, v) <= 2*min(u, v) for (_, u), (_, v) in zip(leaves, leaves[1:]))
        assert all(mass(a, a+d) <= threshold for a, d in leaves)
        charge = sum(Q(threshold**2, d) for a, d in leaves if d < N)
        cost = sum(Q(mass(a, a+d)**2, d) for a, d in leaves)
        assert charge <= 24*cost
        cuts = []
        for a, d in leaves:
            if a+d > n:
                break
            mode = Counter(masks[a:a+d]).most_common(1)[0][0]
            occ = [i for i in range(a, a+d) if masks[i] == mode]
            cuts.append((occ[len(occ)//2], d))
        length = 0
        for (a, u), (b, v) in zip(cuts, cuts[1:]):
            length += b-a
            assert mass(a, b) <= 2*threshold
            for i in (a, b):
                assert 64*masks[a:b].count(masks[i]) >= b-a
            assert max(u, v) <= 32*(b-a) and b-a <= 2*N
            stats["short" if min(u, v) < N else "full"] += 1
        assert n-length <= 3*N
        stats["leaves"] += len(leaves)
    print("dyadic partition", dict(stats))
    assert stats["short"]*stats["full"] > 0


def soft(x):
    return max(x, 0)+log1p(exp(-abs(x)))


def average_residual(x, y):
    if abs(y-x) < 1e-8:
        return residual_factor((x+y)/2)
    return (soft(-x)-soft(-y))/(y-x)


def actual():
    rows = [((1, p, c), 1 if c > p else -1, 1/16)
            for p in range(5) for c in range(1, 5) if p != c]
    B = 9
    stats = Counter()

    def info(a, u):
        z = [[max(0., dot(x, v)) for v in u] for x, y, b in rows]
        margins = [y*dot(a, heights) for (_, y, _), heights in zip(rows, z)]
        beta = [b*residual_factor(m) for (_, _, b), m in zip(rows, margins)]
        G = -sum(b*soft(-m) for (_, _, b), m in zip(rows, margins))
        g = tuple(sum(beta[i]*row[1]*z[i][j] for i, row in enumerate(rows)) for j in (0, 1))
        return z, margins, beta, G, g

    for _ in range(350):
        T = rng.randrange(3, 27)
        step = rng.uniform(.0002, .006)
        a0 = a = tuple(rng.uniform(-1.5, 1.5) for _ in (0, 1))
        u0 = u = tuple(tuple(rng.uniform(-.65, .65) for _ in range(3)) for j in (0, 1))
        initial = info(a0, u0)
        z0, _, beta0, g0, _ = initial
        path, lengths, mag, q = [], [0., 0.], [0., 0.], 0.
        for t in range(T):
            z, margins, beta, G, g = info(a, u)
            fixed = info(a, u0)
            path.append((a, z, beta, g, fixed))
            q += norm2(g)
            uu = []
            for j in (0, 1):
                mag[j] = max(mag[j], abs(a[j]))
                sel = [i for i, v in enumerate(z) if v[j] > 0]
                lengths[j] += abs(a[j])*sum(beta[i] for i in sel)
                h = tuple(sum(beta[i]*rows[i][1]*rows[i][0][d] for i in sel) for d in range(3))
                uu.append(shifted(u[j], h, step*a[j]))
            a, u = shifted(a, g, step), tuple(uu)
        z1, m1, _, g1, _ = info(a, u)
        _, ma, _, gmid, _ = info(a, u0)
        pure = 0.
        for i, (x, y, wt) in enumerate(rows):
            coeff = wt*average_residual(ma[i], m1[i])
            pure += coeff*y*sum(a[j]*(z1[i][j]-z0[i][j]) for j in (0, 1))
        assert isclose(pure, g1-gmid, rel_tol=1e-8, abs_tol=1e-10)
        H = max(1., norm2(a)**.5, max(map(max, z1)),
                max(norm2(pt[0])**.5 for pt in path), max(max(map(max, pt[1])) for pt in path))
        mag = [max(mag[j], abs(a[j])) for j in (0, 1)]
        err2 = 0.
        for ak, zk, beta, g, fixed in path:
            err = shifted(g, fixed[4], -1)
            err2 += norm2(err)
            bound = 0.
            for j in (0, 1):
                reach = B**2*step*lengths[j]
                active = [i for i in range(len(rows)) if z0[i][j] or zk[i][j]]
                bound += reach*(1+2*H*mag[j])*sum(max(beta[i], fixed[2][i]) for i in active)
                for i in range(len(rows)):
                    stats["gate checks"] += 1
                    assert abs(zk[i][j]-z0[i][j]) <= reach+1e-12
                    if bool(zk[i][j]) != bool(z0[i][j]):
                        stats["switch from start"] += 1
                    if zk[i][j] and zk[i][j] >= 2*reach:
                        assert z1[i][j] and z0[i][j]
            assert norm2(err)**.5 <= bound+1e-10
        assert (gmid-g0)/step >= (.75-H**2*step)*q-err2-1e-9
        stats["endpoint identities"] += 1
    print("simultaneous updates", dict(stats))
    assert stats["switch from start"] > 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    dyadic()
    actual()
