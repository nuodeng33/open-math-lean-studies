"""Finite variable-clock comparisons with strict activity changes."""
from math import expm1, log
from random import Random

from verify_o8_fixed_mask_residual_time import softplus, window_square
from verify_o8_residual_clock import dot, norm2, shifted, simulate


def check(rows, kappa, step, n, length, states):
    tau = [0.]
    velocities, gains, parameters, gates = [], [], [], []
    b = 2*length+1
    pairs = unequal = active = closed = 0
    for state in states:
        loss = sum(w*softplus(-y*dot(state.a, z))
                   for (_, y, w), z in zip(rows, state.z))
        p = -expm1(-kappa*loss)
        assert 0 < p <= 1
        tau.append(tau[-1]+p)
        gains.append(-loss-log(p)/kappa)
        parameters.append(state.a+sum(state.u, ()))
        d = list(state.g)
        gates.append([[dot(x, v) for v in state.u] for x, _, _ in rows])
        for j in range(2):
            for q in range(3):
                d.append(state.a[j]*sum(y*x[q]*r for (x, y, _), z, r in
                                      zip(rows, state.z, state.beta) if z[j] > 0))
        velocities.append(tuple(d))
    budget = 0.
    for t, state in enumerate(states):
        p = tau[t+1]-tau[t]
        errmax = 0.
        envelope = [[0., 0.] for _ in rows]
        for s in range(t):
            if tau[t]-tau[s] > n+1:
                continue
            err = 0.
            different = False
            for i, (_, y, _) in enumerate(rows):
                for j in range(2):
                    w, z = gates[s][i][j], gates[t][i][j]
                    if (w > 0) == (z > 0):
                        continue
                    different = True
                    coeff = state.beta[i]*y*state.a[j]
                    err += coeff*abs(w)
                    envelope[i][j] = max(envelope[i][j], coeff*abs(w))
                    if coeff > 0:
                        active += int(z > 0)
                        closed += int(z <= 0)
            errmax = max(errmax, err)
            diff = shifted(parameters[t], parameters[s], -1)
            rhs = dot(velocities[t], diff)-b*p*norm2(diff)-err
            assert p*(gains[t]-gains[s]) >= rhs-1e-8*(1+abs(rhs))
            pairs += 1
            unequal += different
        assert errmax <= sum(map(sum, envelope))+1e-10
        budget += errmax/step
    scales = {0., n}
    scales.update(y-x for x in tau[1:] for y in tau[1:] if x < y <= x+n)
    X = max(window_square(tau, velocities, lag) for lag in scales)
    V = sum(norm2(d) for d in velocities)
    U = max(gains)-gains[0]
    assert b*step*n <= 1/8
    assert X <= 12*(n*V+n*n*U/step+n*budget)+1e-7
    return pairs, unequal, active, closed


def main():
    rng = Random(862543)
    stats = []
    for L in (4, 6):
        for scale in (1, 10, 100, 1000):
            for eps in (.2, 1.):
                rows = [((1, p, c), 1 if p < c else -1, eps/L**2+(1-eps)*(c == L)/L)
                        for p in range(L+1) for c in range(1, L+1) if p != c]
                K = 1/min(w for x, y, w in rows)
                eta = 1/2048
                for _ in range(10):
                    a = tuple(scale*rng.uniform(-1, 1) for j in range(2))
                    u = tuple(tuple(rng.uniform(-1, 1) for _ in range(3)) for j in range(2))
                    states, _, _ = simulate(rows, 1., eta, a, u)
                    stats.append(check(rows, K, eta, 16., L, states))
    totals = list(map(sum, zip(*stats)))
    assert min(totals) > 0
    print("paths, time pairs, changes, correct entries, correct closures",
          len(stats), *totals)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
