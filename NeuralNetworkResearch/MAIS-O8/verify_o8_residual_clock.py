"""Finite replay of the inequalities in RESIDUAL-CLOCK-FIRST-PASSAGE.md.

Run python -B verify_o8_residual_clock.py with assertions enabled.
The seeded floating-point paths use the original simultaneous logistic
step (including inactive rows); only the displayed finite inequalities
are checked. These tests use no estimates of the compactness thresholds.
They neither certify the asymptotic arguments nor exhibit infinite
reversals or unbounded growth.
"""
from math import e, exp
from random import Random
from typing import NamedTuple


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def shifted(x, y, c):
    return tuple(a+c*b for a, b in zip(x, y))


def norm2(x):
    return dot(x, x)


def residual_factor(margin):
    y = exp(-abs(margin))
    return (y if margin >= 0 else 1)/(1+y)


class Step(NamedTuple):
    a: tuple
    u: tuple
    z: list
    beta: list
    hinge: float
    g: tuple
    R: float
    W: float


def simulate(rows, M, eta, a, u):
    """Include inactive gates in the all-input residuals."""
    states = []
    switches = small = 0
    for _ in range(15):
        z = [tuple(max(0., dot(x, v)) for v in u) for x, y, weight in rows]
        beta = [w*residual_factor(y*dot(v, a))
                for (x, y, w), v in zip(rows, z)]
        hinge = sum(w*max(0., -y*dot(v, a))
                    for (x, y, w), v in zip(rows, z))/M**2
        g = tuple(sum(y*b*v[j] for (x, y, w), v, b in zip(rows, z, beta))
                  for j in range(2))
        Rj = [sum(b for b, v in zip(beta, z) if v[j] > 0) for j in range(2)]
        W = sum(t*t*r for t, r in zip(a, Rj))
        R = sum(b for b, v in zip(beta, z) if max(v) > 0)
        # With rho=0.1 check the necessary inequalities for poor coverage.
        if W < .1*R*norm2(a):
            assert min(a[0]**2, a[1]**2) < .1*norm2(a)
            assert Rj[int(abs(a[1]) > abs(a[0]))] < .2*R
            small += 1
        if states and any((v[j] > 0) != (z0[j] > 0)
                          for v, z0 in zip(z, states[-1].z) for j in range(2)):
            switches += 1
        states.append(Step(a, u, z, beta, hinge, g, R, W))
        h = []
        for j in range(2):
            vector = (0., 0., 0.)
            for (x, y, w), v, b in zip(rows, z, beta):
                if v[j] > 0:
                    vector = shifted(vector, x, y*b)
            h.append(vector)
        u = tuple(shifted(v, direction, eta*t)
                  for v, direction, t in zip(u, h, a))
        a = shifted(a, g, eta)
    return states, switches, small


def check_windows(states, rows, M, eta):
    """Test every positive-length window in the 15 states, at fixed M."""
    windows = changed = 0
    omega = min(w for x, y, w in rows)
    largest_x2 = max(norm2(x) for x, y, w in rows)
    v_sep = (0, -1, 1)
    for s, start in enumerate(states):
        q = J = J_union = tau = integrated_hinge = 0.
        for t in range(s+1, len(states)):
            current, end = states[t-1], states[t]
            q += eta**2*norm2(current.g)/M**2
            integrated_hinge += eta*current.hinge
            tau += eta*current.R
            # (15) uses the old readouts and the actual hidden increments.
            velocity = sum(a*dot(v_sep, shifted(new, old, -1))
                           for a, new, old in zip(current.a, end.u, current.u))
            assert velocity >= eta*current.W-1e-11
            for (x, y, w), z, beta, z0 in zip(rows, current.z, current.beta, start.z):
                term = eta*y*beta*dot(start.a, shifted(z, z0, -1))/M**2
                J += term
                if max(z) > 0:
                    J_union += term
            if abs(J-J_union) > 1e-15:
                changed += 1
            duration = (t-s)*eta
            da = shifted(end.a, start.a, -1)
            # Radial inequality (4), integrated comparison (6), active-union
            # comparison (7). These three formulas do not use the band (3).
            assert ((norm2(end.a)-norm2(start.a))/M**2 <=
                    -2*integrated_hinge+2*duration/(e*M**2)+q+1e-9)
            assert (.5*norm2(da)/M**2+integrated_hinge+J <=
                    duration*(start.hinge+1/(e*M**2))+.5*q+1e-9)
            assert dot(start.a, da)/M**2 >= J_union-start.hinge*tau/omega-1e-9
            # The logistic derivative inequality and the four-product
            # expansion of (24), with the direct hidden displacement bound.
            left = sum(4*(b0-b)**2/w for b0, b, (_, _, w)
                       in zip(start.beta, end.beta, rows))
            mid = sum(y*(b0-b)*(dot(z, end.a)-dot(z0, start.a))
                      for b0, b, z0, z, (x, y, w)
                      in zip(start.beta, end.beta, start.z, end.z, rows))
            right = dot(da, shifted(start.g, end.g, -1))
            cross = sum(y*(b0*dot(end.a, shifted(z, z0, -1))
                           +b*dot(start.a, shifted(z0, z, -1)))
                        for b0, b, z0, z, (x, y, w)
                        in zip(start.beta, end.beta, start.z, end.z, rows))
            assert left <= mid+1e-8
            assert abs(mid-right-cross) <= 1e-8
            du2 = sum(norm2(shifted(u1, u0, -1)) for u1, u0 in zip(end.u, start.u))
            assert cross**2 <= 2*largest_x2*du2*(norm2(start.a)+norm2(end.a))+1e-10
            windows += 1
    return windows, changed


def run():
    rng = Random(23010)
    total = switched = poor = different = 0
    for _ in range(240):
        L = rng.choice((4, 5, 6))
        eps = rng.choice((1, .2))
        B = 2*L+1
        rows = [((1, p, c), 1 if c > p else -1,
                 eps/L**2+(1-eps)*(c == L)/L)
                for p in range(L+1) for c in range(1, L+1) if c != p]
        eta = 1/(32*B**3)
        M = rng.choice((.1, 1, 5, 50))
        scale = rng.choice((1, 20, 100))
        a = tuple(rng.choice((-1, 1))*rng.uniform(.5, 1.5)*M for _ in range(2))
        u = tuple(tuple(scale*rng.uniform(-1, 1) for _ in range(3)) for _ in range(2))
        states, switches, small = simulate(rows, M, eta, a, u)
        n, distinct = check_windows(states, rows, M, eta)
        total += n
        different += distinct
        switched += switches
        poor += small
    assert total == 25200 and poor and switched and different
    print("Logistic windows:", total, "mask changes:", switched,
          "poor coverage states:", poor, "distinct J values:", different)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    run()
    print("PASS")
