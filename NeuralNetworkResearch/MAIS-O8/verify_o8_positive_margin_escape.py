"""Finite algebra and simultaneous-update checks for POSITIVE-MARGIN-ESCAPE.md.

Run with python -B. No dependence on other O8 scripts. The tests do not
compute a sufficient entry norm or certify any infinite trajectory.
"""
from collections import Counter
from fractions import Fraction as Q
from math import exp, isclose, sqrt
from random import Random


def grid(L):
    return [((1, p, c), 1 if c > p else -1)
            for c in range(1, L+1) for p in range(L+1) if c != p]


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def norm2(rows):
    return sum(dot(row, row) for row in rows)


def margins(rows, data):
    return [y*sum(row[0]*max(dot(row[1:], x), 0) for row in rows)
            for x, y in data]


def rational_tests(stats, rng):
    for L in (4, 5, 6, 11, 17):
        data = grid(L)
        B = 2*L+1
        for m in (3, 4, 7, 13):
            # The first two rows separate all inputs. Extra rows have only
            # ties or a zero readout. Work with the unnormalized vector and
            # clear its Euclidean norm in the speed test.
            rows = [(1, 0, -1, 1), (-1, 0, 1, -1), (10*m, 0, 0, 0)]
            for j in range(3, m):
                rows.append((0, -j, 1, 0))
            N2 = norm2(rows)
            f = margins(rows, data)
            assert min(f) == 1
            psi = Q(1, N2)
            lo, hi = psi/2, 2*psi
            assert 8*m*m*hi**2 < 1
            support = [(x, y) for (x, y), z in zip(data, f) if z == 1]
            for _ in range(8):
                r = [rng.randint(1, 9) for _ in support]
                probs = [Q(k, sum(r)) for k in r]
                G, mass, velocity = [], [], []
                for a, *u in rows:
                    g, h, total = 0, [0]*3, 0
                    for (x, y), prob in zip(support, probs):
                        z = dot(u, x)
                        mask = Q(rng.randint(0, 4), 4) if z == 0 else int(z > 0)
                        g += prob*y*max(z, 0)
                        total += mask*prob
                        for i in range(3):
                            h[i] += mask*prob*y*x[i]
                    assert dot(u, h) == g
                    assert h[2]-h[1] >= total
                    G.append([g, *(a*z for z in h)])
                    da = g-2*psi*a
                    du = [a*z-2*psi*y for y, z in zip(u, h)]
                    assert dot(du, h)+2*psi*da == a*(dot(h, h)-4*psi**2)
                    mass.append(total if a*a >= N2*(lo/(m*B))**2 else 0)
                    velocity.append([da, *du])
                assert sum(mass) >= 1 and max(mass) >= Q(1, m)
                assert sum(dot(x, y) for x, y in zip(rows, G)) == 2*psi*N2
                assert sum(dot(x, y) for x, y in zip(rows, velocity)) == 0
                assert sum(dot(x, y) for x, y in zip(G, velocity)) == norm2(velocity)
                c = (lo/(m*B))**2*(Q(1, 2*m*m)-4*hi**2)**2/(B**2+4*hi**2)
                assert norm2(velocity) >= N2*c
                stats["rational speed tests"] += 1


def actual_tests(stats, rng):
    for L in (4, 5, 9, 17):
        data, B = grid(L), 2*L+1
        for m in (3, 5, 8):
            for _ in range(32):
                eps = rng.choice((1, 0.2, 0.001))
                scale = rng.uniform(0.4, 3)
                rows = [(scale, 0, -scale, scale), (-scale, 0, scale, -scale)]
                # Ties and gates close to a boundary can change sign.
                for j in range(2, m):
                    p = rng.randrange(L+1)
                    v = rng.uniform(0.002, 0.01)/L
                    rows.append((rng.uniform(-0.2, 0.2), -p*v+rng.choice((-1, 0, 1))*1e-11, v, 0))
                N2 = norm2(rows)
                f = margins(rows, data)
                assert min(f) > 0
                wt = [eps/L**2+(1-eps)/L*(x[2] == L) for x, y in data]
                beta = [w*exp(-z)/(1+exp(-z)) for w, z in zip(wt, f)]
                R = sum(beta)
                eta = rng.choice((0.01, 0.1, 1, 10, 100))
                if eta*R*B > 0.25:
                    eta = 1/(8*R*B)
                tau = eta*R
                out, vel = [], []
                for a, *u in rows:
                    h = [sum(y*b*x[j] for b, (x, y) in zip(beta, data) if dot(u, x) > 0)
                         for j in range(3)]
                    g = dot(u, h)
                    out.append((a+eta*g, *(x+eta*a*y for x, y in zip(u, h))))
                    vel.append((g/R, *(a*x/R for x in h)))
                n2 = norm2(out)
                mean = sum(b*z for b, z in zip(beta, f))/R
                assert isclose(n2, N2+4*tau*mean+tau*tau*norm2(vel), rel_tol=2e-13)
                assert norm2(vel) <= B*B*N2
                assert n2 <= 2*N2 and n2 >= N2*(1-1e-14)
                assert R <= exp(-min(f))*(1+1e-14)
                diff = [tuple(z/sqrt(n2)-(x+tau*(g-2*mean*x/N2))/sqrt(N2)
                              for x, z, g in zip(old, new, step))
                        for old, new, step in zip(rows, out, vel)]
                assert sqrt(norm2(diff)) <= 10*(B*tau)**2+2e-14
                stats["simultaneous updates"] += 1
                stats["updates with mask changes"] += any(
                    (dot(old[1:], x) > 0) != (dot(new[1:], x) > 0)
                    for old, new in zip(rows, out) for x, _ in data)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    stats, rng = Counter(), Random(81713)
    rational_tests(stats, rng)
    actual_tests(stats, rng)
    assert all(stats.values())
    print(dict(stats))
