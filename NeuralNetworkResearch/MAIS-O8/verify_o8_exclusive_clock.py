"""Exact local clock calculations. The prescribed step weights are rational."""
from collections import Counter
from fractions import Fraction as F
from random import Random


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def shift(x, d):
    return tuple(xi+di for xi, di in zip(x, d, strict=True))


def minus(x, y):
    return tuple(xi-yi for xi, yi in zip(x, y, strict=True))


L, eta, B = 4, F(1, 128), 9
xs = [(1, p, c) for p in range(L+1) for c in range(1, L+1) if p != c]
ys = [1 if c > p else -1 for _, p, c in xs]
indices = range(len(xs))
rows = (0, 1)
sigma = (1, -1)
v = (0, -1, 1)


def gates(u):
    return [tuple(max(0, dot(x, a)) for a in u) for x in xs]


def step(u, r, beta, stats):
    z = gates(u)
    negative = [i for i in indices if ys[i]*dot(z[i], r) < 0]
    retained, separate = [], []
    active = [i for i in indices if any(z[i])]
    for i in active:
        if negative or all(z[i]):
            retained.append(i)
        else:
            j = int(z[i][1] > 0)
            assert r[j]*ys[i] > 0
            separate.append((i, j))
    R = sum(beta[i] for i in active)
    p = sum(beta[i] for i in retained)+sum(abs(r[j])*beta[i] for i, j in separate)
    assert R > 0 and 0 < p <= max(F(1), sum(map(abs, r)))*R
    dr = tuple(eta*sum(ys[i]*beta[i]*z[i][j] for i in active) for j in rows)
    du = [tuple(eta*r[j]*sum(ys[i]*beta[i]*xs[i][d] for i in active
                             if z[i][j]) for d in range(3)) for j in rows]
    assert sum(dot(x, x) for x in du) <= 8*B**2*(eta*p)**2
    assert all(r[j]*sigma[j] > 0 for j in rows)
    proj = sum(sigma[j]*dot(v, du[j]) for j in rows)
    if negative:
        mass = [sum(beta[i] for i in active if z[i][j]) for j in rows]
        assert p == R
        assert proj >= eta*sum(abs(r[j])*mass[j] for j in rows)
        stats["negative pre-steps"] += 1
    else:
        assert proj >= eta*p*min(1, abs(r[0])+abs(r[1]))
        stats["nonnegative pre-steps"] += 1
        stats["separate inputs"] += len(separate)
        stats["shared inputs"] += len(retained)
        stats["slower clocks"] += p < R
    return ([shift(u[j], du[j]) for j in rows], shift(r, dr),
            (r, z, retained, separate, beta, eta*p, not negative))


def compare(start, history, end, stats):
    old, z0, *_ = history[start]
    J = D = tau = 0
    for _, z, keep, deleted, beta, dt, _ in history[start:]:
        J += eta*sum(beta[i]*ys[i]*dot(old, minus(z[i], z0[i])) for i in keep)
        D += eta*sum(beta[i]*abs(old[j])*z[i][j] for i, j in deleted)
        tau += dt
    delta = minus(end, old)
    assert D >= 0 and abs(J) <= 8*B**2*tau**2
    assert dot(old, delta) >= J+D
    assert dot(end, end)-dot(old, old) >= 2*D-16*B**2*tau**2
    stats["comparisons"] += 1


def run():
    rng = Random(85133)
    stats = Counter()
    for trial in range(96):
        # Both rows have correct exclusive inputs in the separated case.
        # Other trials include shared inputs, ties and near-zero preactivations.
        if trial % 3 == 0:
            u = [(F(0), F(-1), F(1)), (F(0), F(1), F(-1))]
            r = (F(1), -F(1, 8+trial))
        elif trial % 3 == 1:
            u = [(F(1), F(0), F(1)), (F(1), F(1), F(0))]
            r = (F(1), -F(1))
        else:
            u = [(F(1), F(0), F(1)), (F(1), F(1), F(0))]
            r = (F(1), -F(4, 5))
        history = []
        for k in range(5):
            raw = [rng.randint(1, 9) for _ in indices]
            if trial % 3 == 2 and k == 0:
                raw[0] += 1024
            beta = [F(x, sum(raw)) for x in raw]
            u, r, rec = step(u, r, beta, stats)
            history.append(rec)
            assert all(abs(x) <= 2 for x in r)
            for s, record in enumerate(history):
                if record[-1]:
                    compare(s, history, r, stats)
                    stats["crossing comparisons"] += not rec[-1]
    assert min(stats[key] for key in ("crossing comparisons", "negative pre-steps",
               "slower clocks", "separate inputs", "shared inputs")) > 0
    print(dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    run()
