"""Local checks for POWER-PULSES.md. No asymptotic certificate."""
from math import log
from random import Random

from verify_o8_residual_clock import dot, norm2, shifted, simulate, residual_factor


def velocities(state, rows):
    h, r = [], []
    for j in range(2):
        v = (0., 0., 0.)
        mass = 0.
        for (x, y, _), z, beta in zip(rows, state.z, state.beta):
            if z[j] > 0:
                v = shifted(v, x, y*beta)
                mass += beta
        h.append(tuple(state.a[j]*t for t in v))
        r.append(mass)
    return h, r, state.g+h[0]+h[1]


def test():
    rng = Random(155411)
    pairs = local = rises = 0
    for L in (4, 5, 6):
        rows = [((1, p, c), 1 if c > p else -1, 1/L**2)
                for p in range(L+1) for c in range(1, L+1) if c != p]
        B = 2*L+1
        for _ in range(70):
            step = 10**rng.uniform(-4.5, -1)
            a = tuple(rng.uniform(-5, 5) for _ in range(2))
            u = tuple(tuple(rng.uniform(-2., 2.) for _ in range(3)) for _ in range(2))
            states, _, _ = simulate(rows, 1., step, a, u)
            for t, s in zip(states, states[1:]):
                if any((x > 0) != (y > 0) for z, zz in zip(t.z, s.z) for x, y in zip(z, zz)):
                    continue
                v, r, d = velocities(t, rows)
                w, q, e = velocities(s, rows)
                gap = rem = 0.
                for (x, y, _), z, zz, b, c in zip(rows, t.z, s.z, t.beta, s.beta):
                    delta = y*(dot(s.a, zz)-dot(t.a, z))
                    gap += (b-c)*delta
                    rem += (b+c)*y*sum(t.g[j]*dot(v[j], x) for j in range(2) if z[j] > 0)
                    assert (b-c)**2 <= (b+c)*(b-c)*delta+1e-14
                value = step*dot(d, shifted(d, e, -1))+step**2*rem
                assert -1e-12 <= gap and abs(gap-value) <= 1e-10*(1+gap)
                pairs += 1
                for j in range(2):
                    other = 1-j
                    err = norm2(t.g)+norm2(v[other])
                    nxt = norm2(s.g)+norm2(w[other])
                    first = 2*B**2*t.a[j]**2*(r[j]+q[j])*gap
                    second = 2*step**2*B**2*err
                    assert norm2(shifted(w[j], v[j], -1)) <= first+second+1e-10
                    if step*B**2*t.a[j]**2*(r[j]+q[j]) <= .25:
                        upper = 10*(1+B**2)*(err+nxt+step**2*norm2(v[j]))
                        assert norm2(w[j])-norm2(v[j]) <= upper+1e-10
                        local += 1
                        rises += norm2(w[j]) > norm2(v[j])+1e-12
    jumps = 0
    for _ in range(5000):
        m = rng.uniform(-15, 85)
        n = m-rng.uniform(1, 40)
        b, c = residual_factor(m), residual_factor(n)
        if c >= 4*b:
            assert (b-c)*(n-m) >= .75*c*log(4)-1e-15
            jumps += 1
    print("fixed-mask pairs, local tests, rising velocities, jump tests", pairs, local, rises, jumps)
    assert min(pairs, local, rises, jumps) > 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    test()
