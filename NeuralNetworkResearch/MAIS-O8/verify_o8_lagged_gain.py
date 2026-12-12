"""LAGGED-DEEP-GAIN.md: finite comparisons only, run without -O."""
from collections import Counter
from fractions import Fraction as F
from random import Random
from math import sqrt, exp, log1p, isclose
from verify_o8_weighted_height import ordinary_rows

rng = Random(8625763)
stats = Counter()


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def lag_checks():
    for n in (1, 2, 3, 7, 14):
        for N in (1, 2, 5, 12, 20):
            P = N*(N+1)//2
            for _ in range(8):
                g = [[F(rng.randint(-6, 7), rng.randint(1, 5))
                      for j in range(3)] for k in range(n)]
                G = [F(rng.randint(-16, 7), 8) for k in range(n)]
                cross = loss = F(0)
                counts = [0]*n
                for t in range(n):
                    for h in range(1, N+1):
                        s = max(t-h, 0)
                        loss += G[t]-G[s]
                        for k in range(s, t):
                            cross += dot(g[k], g[t])
                            counts[k] += 1
                assert loss <= P*(max(G)-G[0])
                assert counts == [sum(min(n-k-1, h) for h in range(1, N+1))
                                  for k in range(n)]
                square = F(0)
                for t in range(n+N):
                    x = [sum(g[k][j] for k in range(max(0, t-N), min(t+1, n)))
                         for j in range(3)]
                    square += dot(x, x)
                assert 2*cross == square-(N+1)*sum(dot(x, x) for x in g)
                stats["lag checks"] += 1
                stats["negative cross terms"] += cross < 0
                stats["short horizons"] += n < N


def trajectory(rows, width, scale, eta):
    a = [rng.uniform(-1, 1) for _ in range(width)]
    u = [[rng.uniform(-1, 1)*scale for i in range(3)] for j in a]
    for k in range(14):
        z = [[max(0., dot(w, x)) for w in u] for x, _, _ in rows]
        m = [y*dot(a, h) for h, (_, y, _) in zip(z, rows)]
        ex = [exp(-abs(t)) for t in m]
        beta = [w*(1 if t < 0 else e)/(1+e)
                for e, t, (_, _, w) in zip(ex, m, rows)]
        G = -sum(w*(max(-t, 0)+log1p(e)) for e, t, (_, _, w) in zip(ex, m, rows))
        g = [sum(y*b*h[j] for (_, y, _), b, h in zip(rows, beta, z))
             for j in range(width)]
        d = sum(a[j]**2*b for b, h in zip(beta, z) for j in range(width) if h[j])
        yield a, z, m, beta, G, g, d
        u = [[c+eta*r*sum(y*b*x[i] for (x, y, _), b, h in zip(rows, beta, z)
                          if h[j] > 0) for i, c in enumerate(w)]
             for j, (w, r) in enumerate(zip(u, a))]
        a = [x+eta*y for x, y in zip(a, g)]


def vecdiff(a, b):
    return [x-y for x, y in zip(a, b)]


def trajectory_checks():
    for width in (1, 2, 4, 7):
        for scale, eta in ((.025, .03), (.8, .002), (15, .005)):
            for case in range(6):
                L = 4+case % 3
                B = 2*L+1
                rows = ordinary_rows(L, (.02, 1.)[case % 2])
                states = list(trajectory(rows, width, scale, eta))
                H = max(1, max(sqrt(dot(a, a)) for a, *_ in states))
                assert eta*H**2 < 1
                for t, (a, z, m, beta, G, g, d) in enumerate(states):
                    for s in range(max(0, t-5), t):
                        b, p, v, r, F0, h, d0 = states[s]
                        change = [vecdiff(x, y) for x, y in zip(z, p)]
                        terminal = sum(y*c*dot(b, delta)
                                       for (_, y, _), c, delta in zip(rows, beta, change))
                        tangent = dot(g, vecdiff(a, b))+terminal
                        assert G-F0+1e-9 >= tangent
                        W = sum(y*c*dot(bk, vecdiff(zn, zk))
                                for k in range(s, t)
                                for bk, pp, _, br, *_ in [states[k]]
                                for (_, y, _), c, zn, zk in zip(rows, br, states[k+1][1], pp))
                        energy = sum(dot(w, w)+v0 for *_, w, v0 in states[s:t+1])
                        assert abs(terminal-W) <= 1e-9+100*B**4*eta**1.5*H*(t-s)*energy
                        stats["terminal tangents"] += 1
                        if t != s+1:
                            continue
                        stats["gate changes"] += sum((x > 0) != (y > 0)
                            for i, j in zip(z, p) for x, y in zip(i, j))
                        J = dot(vecdiff(r, beta), vecdiff(m, v))
                        error = sum(y*(c*dot(a, x)-e*dot(b, x)) for (_, y, _), c, e, x
                                    in zip(rows, r, beta, change))
                        assert isclose(J, eta*dot(vecdiff(h, g), h)+error,
                                       abs_tol=1e-9, rel_tol=1e-10)
                        assert 4*sum((sqrt(x)-sqrt(y))**2 for x, y in zip(r, beta)) <= J+1e-9
                        assert J <= 1e-9+20*B**4*eta*energy
                        stats["monotonicity identities"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    lag_checks()
    trajectory_checks()
    assert all(stats.values())
    print(dict(stats))
