"""Finite checks for FIXED-MASK-RESIDUAL-TIME.md. No output files."""
from fractions import Fraction as F
from math import ceil, exp, expm1, log, log1p
from random import Random
from verify_o8_residual_clock import dot, norm2, shifted, simulate


def window_square(tau, d, b):
    return sum(dot(x, y) * max(0, b-abs(tau[k+1]-tau[l+1]))
               for k, x in enumerate(d) for l, y in enumerate(d))


def variable_mesh(counts):
    rng = Random(36190)
    for _ in range(110):
        n = rng.randrange(1, 11)
        t = [F(0)]
        d = []
        for k in range(n):
            t.append(t[-1]+rng.choice((F(1), F(1, 9), F(1, 2**30),
                                       F(rng.randrange(1, 12), 12))))
            d.append(tuple(rng.randrange(-5, 6) for _ in range(3)))
        V = sum(map(norm2, d))
        for b in (F(1, 2**32), F(1, 6), F(1), F(2), F(7), F(16)):
            a = endpoint = F(0)
            for k in range(n):
                for l in range(k):
                    # Integral of [b+t_{l+1}-x]_+ on cell k.
                    z = b+t[l+1]
                    area = (max(0, z-t[k])**2-max(0, z-t[k+1])**2)/2
                    coeff = dot(d[k], d[l])
                    a += area/(t[k+1]-t[k])*coeff
                    endpoint += max(0, z-t[k+1])*coeff
            # Compute the box integral directly on its constancy intervals.
            cuts = sorted(set(t[1:]+[v+b for v in t[1:]]))
            integral = F(0)
            for left, right in zip(cuts, cuts[1:]):
                ids = [k for k in range(n) if left-b < t[k+1] <= left]
                total = tuple(sum(d[k][j] for k in ids) for j in range(3))
                integral += norm2(total)*(right-left)
            assert integral == window_square(t, d, b) == 2*endpoint+b*V
            assert (a-endpoint)**2 <= V*integral
            counts[0] += 1


def pieces(counts):
    rng = Random(980163)
    for n in range(1, 129):
        tau, p, rows, a = [F(0)], [], [], []
        for _ in range(n):
            u = F(rng.randrange(1, 1025), 1024)
            tau.append(tau[-1]+u)
            p.append(u)
            pair = (u*F(rng.randrange(51), 100), u/2)
            rows.append((pair[0]+u/2, pair[1]-pair[0]))
            a.append((rng.randrange(-30, 30), rng.randrange(-30, 30)))
        for N in (F(16), F(21), F(32)):
            if 4*tau[-1] < N:
                continue
            k = ceil(2*tau[-1]/N)
            w = tau[-1]/k
            assert N/4 <= w <= N/2
            for block in range(k):
                ids = [j for j, t in enumerate(tau[1:]) if w*block < t <= w*(block+1)]
                total = sum(p[j] for j in ids)
                assert N/8 <= total <= N
                masses = [sum(rows[j][r] for j in ids) for r in (0, 1)]
                r = int(masses[1] > masses[0])
                assert masses[r] >= N/16
                small = sum(p[j]*min(y*y for y in a[j]) for j in ids)
                ref = sum(rows[j][r]*a[j][r]**2 for j in ids)
                diff = 0
                for c in range(2):
                    diff += (masses[r]*sum(p[j]*a[j][c]**2 for j in ids)
                             + total*sum(rows[j][r]*a[j][c]**2 for j in ids)
                             - 2*sum(p[j]*a[j][c] for j in ids)
                             * sum(rows[j][r]*a[j][c] for j in ids))
                assert small <= 32*(total*ref+diff)/N
                counts[1] += 1


def softplus(x):
    return max(0., x)+log1p(exp(-abs(x)))


def transformed(rows, state, K):
    union = [i for i, z in enumerate(state.z) if max(z) > 0]
    R = sum(state.beta[i] for i in union)
    ell = sum(rows[i][2]*softplus(-rows[i][1]*dot(state.a, state.z[i]))
              for i in union)
    p = -expm1(-K*ell)
    psi = -ell-log(p)/K
    assert R <= p+1e-13 and p <= K*R+1e-13
    theta = tuple(state.a)+sum(map(tuple, state.u), ())
    d = list(state.g)
    f = []
    for j in range(2):
        active = [i for i in union if state.z[i][j] > 0]
        f.append(abs(state.a[j])*sum(state.beta[i] for i in active))
        d.extend(state.a[j]*sum(rows[i][1]*state.beta[i]*rows[i][0][q]
                                for i in active) for q in range(3))
    return p, psi, theta, tuple(d), f


def trajectories(counts):
    rng = Random(731182)
    eta = .001
    for L in (4, 5, 6):
        B = 2*L+1
        for eps in (.25, 1.):
            rows = [((1, p, c), 1 if p < c else -1, eps/L**2+(1-eps)*(c == L)/L)
                    for p in range(L+1) for c in range(1, L+1) if p != c]
            K = 1/min(w for x, y, w in rows)
            for _ in range(12):
                a = tuple(rng.uniform(-2, 2) for j in (0, 1))
                u = tuple(tuple(rng.uniform(-.9, 1.1) for _ in range(3)) for j in (0, 1))
                states, _, _ = simulate(rows, 1., eta, a, u)
                mask = lambda t: tuple(tuple(w > 0 for w in z) for z in t.z)
                if states[0].R == 0:
                    continue
                records, tau = [], [0.]
                for state in states:
                    if mask(state) != mask(states[0]):
                        break
                    item = transformed(rows, state, K)
                    records.append(item)
                    tau.append(tau[-1]+item[0])
                for p, psi, theta, d, f in records:
                    for _, first, old, _, _ in records:
                        diff = shifted(theta, old, -1)
                        assert psi-first >= dot(d, diff)/p-B*norm2(diff)-1e-10
                        counts[2] += 1
                vec = [r[3] for r in records]
                V = sum(norm2(z) for z in vec)
                charges = [r[4] for r in records]
                U = max(r[1]-records[0][1] for r in records)
                N = 8.
                lengths = {N, 0.}
                lengths.update(y-x for x in tau[1:] for y in tau[1:] if x < y <= x+N)
                # The box square is continuous piecewise affine in lag.
                X = max(window_square(tau, vec, b) for b in lengths)
                assert B*eta*N <= 1/8
                assert X <= 12*(N*V+N*N*U/eta)+1e-9
                assert window_square(tau, charges, N) <= 5*X+1e-9
                counts[3] += 1
                # Every fixed orientation run, with a selected subset
                # inside it. Test the separator before any history bound.
                for j in (0, 1):
                    lo = 0
                    while lo < len(records):
                        hi = lo+1
                        while hi < len(records) and states[lo].a[j]*states[hi].a[j] > 0:
                            hi += 1
                        ids = list(range(lo, hi, 2))
                        peak = max(abs(states[i].a[j]) for i in ids)
                        travel = sum(records[i][3][4+3*j]-records[i][3][3+3*j]
                                     for i in range(lo, hi))
                        assert sum(charges[i][j]**2 for i in ids) <= peak*abs(travel)+1e-9
                        counts[4] += 1
                        lo = hi


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    stats = [0]*5
    variable_mesh(stats)
    pieces(stats)
    trajectories(stats)
    print("exact cell identities, piece bounds, tangent tests, trajectories, sign runs", stats)
