"""Finite algebra checks only. Uses the simultaneous logistic update at 100 digits."""
from fractions import Fraction as Q
from itertools import product
from collections import Counter
from verify_o8_moving_direction import mp, M, norm, data, evaluate


def dot(a, b):
    return mp.fdot(a, b)


def close(x, y):
    assert abs(x-y) <= M("1e-74")*max(1, abs(x), abs(y)), (x, y)


def replay(seed, L, eta, stats):
    rows = data(L)
    th = mp.matrix([M(x) for x in seed])
    S = norm(th[:2, :])
    S2 = S*S
    history = []
    for _ in range(9):
        nt, z, f, g, gain, beta = evaluate(th, 2, rows, eta)
        a, na = th[:2, :], nt[:2, :]
        bits = [[int(z[i, j] > 0) for j in range(2)] for i in range(len(rows))]
        R = mp.fsum(be for be, mask in zip(beta, bits) if any(mask))
        if not R:
            break
        r = mp.matrix([be*y/R if any(mask) else 0
                       for be, mask, (_, y, _) in zip(beta, bits, rows)])
        tau = eta*R
        close(dot(a, a)+2*tau*dot(f, r)+dot(na-a, na-a), dot(na, na))
        close(norm(na-a-tau*z.T*r), M(0))
        margin = [v*y for v, (_, y, _), mask in zip(f, rows, bits) if any(mask)]
        e = max(0, -min(margin))+max(0, min(margin))
        assert mp.fsum(abs(v*b) for v, b in zip(r, f)) <= e+2*L**2
        stats["radial"] += 1
        for old, X, F in history:
            close(dot(a-old[:2, :], na-a)/S2,
                  tau*dot(r, (f-F-(z-X)*old[:2, :]))/S2)
            for i, (x, _, _) in enumerate(rows):
                for j in range(2):
                    v = dot(th[2+3*j:5+3*j, :], x)
                    err = z[i, j]-X[i, j]-bits[i][j]*(v-old_u(old, j, x))
                    if abs(err) > M("1e-65"):
                        stats["crossing"] += 1
                    assert abs(err) <= abs(old_u(old, j, x))+M("1e-68")
            stats["pairs"] += 1
        # Store the raw row variables as well as readouts for arbitrary resets.
        history.append((th, z, f))
        j = int(max(z[:, 1]) > max(z[:, 0]))
        col, alt = z[:, j], z[:, 1-j]
        val = dot(col, f)/dot(col, col)
        eig = mp.eigsy(z.T*z, eigvals_only=True)
        close(dot(f-val*col, f-val*col)*dot(col, col),
              a[1-j]**2*eig[0]*eig[1])
        trial = val*col
        trial_gain = mp.log(2)-mp.fsum(w*mp.log(1+mp.exp(-y*t))
                                         for t, (_, y, w) in zip(trial, rows))
        diff = f-trial
        remainder = gain-trial_gain-R*dot(r, diff)
        assert -M("1e-70") <= remainder <= dot(diff, diff)/8+M("1e-70")
        stats["single column"] += 1
        th = nt


def old_u(old, j, x):
    return dot(old[2+3*j:5+3*j, :], x)


def discrete(stats):
    # Check the sign-sensitive clipping comparison on rational toy states.
    for y, big, weak, u, v in product((-1, 1), (1, 2, 3), range(-3, 4),
                                      range(5), range(6)):
        x, z = Q(big, 2), Q(weak, 7)
        old = y*(x*u+z*v)
        new = y*(x*u+min(0, z)*v)
        assert new >= min(0, old)
        stats["clipping"] += 1
    steps = [Q(x, 19) for x in (1, 2, 8, 3, 6, 18, 1)]
    for duration in (Q(1, 3), Q(2), Q(17, 19), Q(5, 4)):
        t = Q(0)
        k = 0
        collected = Q(0)
        for i in range(1, 75):
            start = t
            while t < start+duration:
                d = steps[k % len(steps)]
                t += d
                collected += d*(k % 5)/5
                k += 1
            assert t <= i*(duration+1)
            assert collected == sum(steps[j % len(steps)]*(j % 5)/5 for j in range(k))
            stats["windows"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    stats = Counter()
    discrete(stats)
    for L, eta in product((4, 5), map(M, (".0003", ".02", ".17"))):
        for seed in ((".7", "-.3", "3", "1", "-.4", "-.8", "-.3", "2"),
                     ("3", "-3.01", "2", ".7", "-.4", "2", ".7", "-.4"),
                     ("2", "-.3", "-2", "-.2", "1", "-2", "1", "-.2")):
            replay(seed, L, eta, stats)
    assert stats["crossing"] > 0
    print("PASS", dict(stats))
