"""Finite checks for FULL-HEIGHT-AT-REVERSAL.md. Run with assertions.

The geometry test uses integer determinants. Logistic and duration tests
are finite algebra on constructed data, not a proof of orbit behavior.
"""
from itertools import combinations, product
from fractions import Fraction as Q
from math import exp, hypot, isclose
from random import Random


def det(x, y, z):
    return (y[0]-x[0])*(z[1]-x[1])-(y[1]-x[1])*(z[0]-x[0])


def geometry():
    lines = triples = opposite = 0
    for L in (4, 5, 6):
        points = [(p, c) for p in range(L+1) for c in range(1, L+1) if p != c]
        for sign in (-1, 1):
            correct = [x for x in points if sign*(x[1]-x[0]) > 0]
            wrong = list(set(points)-set(correct))
            for (e, d), w in product(combinations(correct, 2), wrong):
                denom = det(e, d, w)
                if denom == 0:
                    # w cannot lie between e,d. Two affine masks picking
                    # opposite ends cannot both be positive there.
                    assert (w[0]-e[0])*(w[0]-d[0]) + (w[1]-e[1])*(w[1]-d[1]) > 0
                    lines += 1
                    continue
                for i in correct:
                    a = det(i, d, w)
                    b = det(e, i, w)
                    h = det(e, d, i)
                    assert a+b+h == denom
                    for k in (0, 1):
                        assert a*e[k]+b*d[k]+h*w[k] == denom*i[k]
                    if b*denom < 0:
                        assert a*denom > 0
                        if h*denom > 0:
                            # V_e <= 0, V_d > 0, V_w > 0 with V_i > 0.
                            # Test rational assignments in units of the
                            # absolute integer coefficients.
                            ve = -abs(h*b)
                            vd = abs(h*a)
                            vw = 3*abs(a*b)
                            vi_num = a*ve + b*vd + h*vw
                            assert 0 < vi_num*denom <= h*vw*denom
                            assert abs(a*ve)+abs(b*vd) < abs(h*vw)
                            opposite += 1
                    triples += 1
    return lines, triples, opposite


def logistic(m):
    e = exp(-abs(m))
    return (e if m >= 0 else 1)/(1+e)


def opposite_sign():
    # Use four active inputs. Each has weight 1/4. The maximizing
    # shared correct input has partner height at most Q. At the
    # wrong input w the partner height is at least Q/3.
    rng = Random(551738)
    cases = suppressed = strong = 0
    for _ in range(12000):
        P = 10**rng.uniform(0, 6)
        Q = 10**rng.uniform(-2, 6)
        H = P*10**rng.uniform(-7, -4)
        b = 10**rng.uniform(-5, 3)
        v = rng.choice([-1, 1, 1, 1])*10**rng.uniform(-5, 4)
        inputs = [(1, P, Q*rng.random()), (1, P*rng.random(), 0),
                  (1, 0, Q), (-1, H, Q*rng.uniform(1/3, 1))]
        g = h = G = V = 0
        for s, x, y in inputs:
            beta = logistic(s*(v*y-b*x))/4
            g += beta*s*x
            h += beta*s*y
            if s == 1:
                G += beta*x
                V += beta*y
        assert g >= G-H-1e-9
        assert max(abs(g), abs(h)) >= .001*min(P, Q)
        cases += 1
        if v*inputs[0][2]-b*P >= 100:
            suppressed += 1
            assert v*inputs[-1][2]-b*H > 0
            assert v*V <= 1/exp(1)+b*G+1e-7
            if G < P/96:
                assert h <= -Q/48
            else:
                assert g >= .01*P
                strong += 1
    return cases, suppressed, strong


def runs():
    rng = Random(702519)
    counts = ends = updates = 0
    for _ in range(500):
        T = 80
        mult = [0]*T
        intervals = []
        for row in range(2):
            k = 0
            while k < T:
                n = min(k+rng.randint(1, 12), T)
                if rng.randrange(3):
                    start = rng.randrange(k, n)
                    if n == T:
                        ends += 1
                    else:
                        counts += 1
                        intervals.append((start, n))
                        for t in range(start, n+1):
                            mult[t] += 1
                k = n
        assert max(mult) <= 4
        jumps = [rng.randint(0, 100) for _ in range(T)]
        charge = sum(sum(jumps[k:n+1]) for k, n in intervals)
        assert charge <= 4*sum(jumps)
        for row in range(2):
            actual = [rng.randint(-10, 10)]
            upper = [max(0, actual[0])]
            bad = 0
            for step in range(T):
                cost = rng.randint(1, 20)
                if actual[-1] > 15 or rng.randrange(3) == 0:
                    bad += cost
                actual.append(actual[-1]+cost-rng.randint(1, 30))
                upper.append(max(upper[-1], 15+20+bad, upper[0]+bad))
                assert actual[-1] <= upper[-1]
                updates += 1
    return counts, ends, updates


def projected():
    # Fixed masks with full span. Prescribed nonnegative residuals suffice
    # for the projected imbalance identities. Evaluate in rational numbers
    # except for the final Euclidean normalization of the weights.
    def dot(x, y):
        return sum(a*b for a, b in zip(x, y))

    rng = Random(812921)
    trials = strong = small = 0
    L = 4
    B = 2*L+1
    xs = [(1, p, c) for p in range(L+1) for c in range(1, L+1) if p != c]
    eta = Q(1, 500)
    for _ in range(2000):
        # One or two positive active coefficients, with random scale gap.
        scale = rng.choice((1, 4, 64, 1024))
        u = [tuple(m*rng.randint(1, 4) for _ in range(3)) for m in (1, scale)]
        i = rng.randrange(len(xs))
        beta = [Q(1, 100) for _ in xs]
        beta[i] += Q(1, 2)
        H = tuple(sum(b*x[j]*(1 if x[2] > x[1] else -1)
                      for x, b in zip(xs, beta)) for j in range(3))
        a = [rng.choice((-1, 1))*min(v)*Q(rng.choice((1, 10, 30, 100)), 100)
             for v in u]
        g = [dot(H, v) for v in u]
        Z = [max(dot(v, x) for x in xs) for v in u]
        J = [dot(v, v)-w*w for v, w in zip(u, a)]
        jp = []
        ds = []
        for j in (0, 1):
            next_u = tuple(x+eta*a[j]*b for x, b in zip(u[j], H))
            next_a = a[j]+eta*g[j]
            jp.append(dot(next_u, next_u)-next_a**2)
            ds.append(eta*eta*(a[j]**2*dot(H, H)-g[j]**2))
            assert jp[j]-J[j] == ds[j]
            assert jp[j] >= (1-eta*eta*dot(H, H))*J[j] >= 0
            assert J[j]+jp[j] <= 3*Z[j]**2
        assert sum((x+y)*d for x, y, d in zip(J, jp, ds)) == dot(jp, jp)-dot(J, J)
        pi = [(x+y)/(hypot(*J)+hypot(*jp)) for x, y in zip(J, jp)]
        assert isclose(hypot(*jp)-hypot(*J), sum(p*float(d) for p, d in zip(pi, ds)),
                       abs_tol=1e-7, rel_tol=1e-8)
        for j in (0, 1):
            assert 0 <= pi[j] <= 1
            if abs(g[j]) > 2*B*abs(a[j])*sum(beta):
                assert pi[j] >= Z[j]**2/(4*B*B*dot(Z, Z))
                strong += 1
            if J[1-j] >= Q(Z[1-j]**2, 2*B*B) and Z[j]*20 < Z[1-j]:
                assert pi[j] <= 6*B*B*Z[j]**2/Z[1-j]**2
                small += 1
        trials += 1
    return trials, strong, small


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("collinear, basis comparisons, sign-constrained examples", geometry())
    print("opposite-sign cases, suppressed, large first gradient", opposite_sign())
    print("charged runs, truncated runs, last-good updates", runs())
    print("projected steps, large derivatives, small-height cases", projected())
