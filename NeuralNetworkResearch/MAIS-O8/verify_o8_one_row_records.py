"""ONE-ROW-RECORDS.md: finite checks. Use Python -B."""
from collections import Counter
from math import isclose, log, sqrt
from random import Random
from verify_o8_weighted_height import ordinary_rows
from verify_o8_residual_clock import dot, norm2, residual_factor, shifted

rng = Random(94100)
stats = Counter()


def calculate(a, u, rows):
    z = [max(dot(u, x), 0.) for x, y, w in rows]
    beta = [w*residual_factor(y*a*gate) for (_, y, w), gate in zip(rows, z)]
    h = tuple(sum(b*y*x[k] for (x, y, w), b, gate in zip(rows, beta, z) if gate > 0)
              for k in range(3))
    return z, h, dot(u, h)


def trial(rows, eta, a, u, L):
    omega = min(w for x, y, w in rows)
    B = 2*L+1
    M = log(8*B*B*L*L/omega)
    old_z = max(calculate(a, u, rows)[0])
    contact = wrong = 0.
    for k in range(12):
        z, h, g = calculate(a, u, rows)
        if max(z) == 0 or a == 0 or abs(a)+norm2(u) > 1e62:
            return
        # An exactly zero vector on a live row is impossible by separation.
        # Exclude floating-point saturation from the evidence.
        if norm2(h) == 0.:
            stats["saturated tails omitted"] += 1
            return
        aa = a+eta*g
        uu = shifted(u, h, eta*a)
        zz, hh, gg = calculate(aa, uu, rows)
        motion = eta**2*(g*g+a*a*norm2(h))
        change = (aa-a)*(aa+a)+sum((y-x)*(y+x) for x, y in zip(u, uu))
        assert isclose(change, 4*eta*a*g+motion, rel_tol=2e-9, abs_tol=1e-8)
        contact_now = any(0 < a*y*t <= M for t, (_, y, _) in zip(z, rows))
        adverse = any(a*y*t < 0 for t, (_, y, _) in zip(z, rows))
        if eta > 4*sqrt(2)/omega:
            assert change >= (1-4*sqrt(2)/(eta*omega))*motion-1e-8
            stats["large steps"] += 1
        if eta >= 8*B*B*L/omega and max(zz) > 0:
            contact += abs(a)*contact_now
            wrong += abs(a)*adverse
            if adverse:
                assert max(zz)+eta*omega*wrong/8 <= old_z+2*B*B*eta*contact+1e-7
                stats["live adverse prefixes"] += 1
                stats["adverse final contacts"] += contact_now
        if abs(a)+abs(aa)+max(z)+max(zz) < 1e5 and abs(aa-a) > 1e-9:
            mid = sum(w*y*x*residual_factor(y*aa*x) for x, (_, y, w) in zip(z, rows))
            curvature = (g-mid)/(aa-a)
            err = gg-mid
            assert curvature >= -1e-6
            assert isclose((1-eta*curvature)*g+err, gg, rel_tol=1e-6, abs_tol=1e-6)
            stats["backwards identities"] += 1
            stats["changed masks"] += any((x > 0) != (y > 0) for x, y in zip(z, zz))
        a, u = aa, uu


def balanced():
    limit = (16., -1., -4.)
    for eps in (.02, .5, 1.):
        rows = ordinary_rows(4, eps)
        assert abs(calculate(0., limit, rows)[2]) < 1e-12
        for case in range(80):
            u = shifted(limit, tuple(rng.uniform(-.01, .01) for _ in range(3)), 1.)
            a = rng.uniform(-1., 1.)
            h = calculate(a, u, rows)[1]
            assert a*dot(limit, h) <= 1e-12
            stats["balanced pairings"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    balanced()
    for L in (4, 5, 6):
        for eps in (.05, 1.):
            rows = ordinary_rows(L, eps)
            w = min(w for x, y, w in rows)
            for eta in (.01, .8, 6*sqrt(2)/w, 9*(2*L+1)**2*L/w):
                for _ in range(60):
                    a = rng.uniform(-1., 1.)/max(1., eta)
                    u = tuple(rng.uniform(-2., 2.) for _ in range(3))
                    trial(rows, eta, a, u, L)
    assert all(stats.values())
    print(dict(stats))
