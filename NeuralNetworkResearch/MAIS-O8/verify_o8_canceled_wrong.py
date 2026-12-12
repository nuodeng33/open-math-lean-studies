"""Numerical replay for CANCELED-WRONG-GATES.md.

Check the static obstruction with decimal bisection and finite local
inequalities with the original simultaneous update. No compactness,
convergence, step threshold or infinite trajectory is certified here.
Run python -B verify_o8_canceled_wrong.py with assertions enabled.
"""
from decimal import Decimal as D, localcontext
from itertools import product
from math import e, sqrt
from random import Random
from verify_o8_residual_clock import simulate, dot, shifted, norm2


def zero(f, lo, hi):
    assert f(lo) < 0 < f(hi)
    for _ in range(200):
        mid = (lo + hi) / 2
        if f(mid) < 0:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def obstruction(r):
    """Compute b,s using the two scalar equations, then check the full grid."""
    Z, x = 10*r, (-r).exp()
    nu = x*x
    lo = (-D(1)).exp()
    powers = [x**j for j in range(6)]

    def odds(t):
        return t / (1+t)

    def root_b(s):
        # t=exp(-b) gives the increasing equation.
        y = (-s).exp()
        ratio = (2*Z-s/2) / (Z-s/2)

        def g(t):
            return (sum(odds(powers[j]*t) for j in (1, 2, 3))
                    - odds(x/t)
                    + ratio*sum(odds(powers[j]*y*t*t) for j in range(2, 6)))
        return -zero(g, lo, D(1)).ln()

    def residual(m):
        return 1 / (1+m.exp())

    def radial(s):
        b = root_b(s)
        m = [r+b, 2*r+b, 3*r+b, r-b, 2*r+s/2, 3*r+s/2, -s/2]
        m.extend(j*r+2*b+s for j in range(2, 6))
        return sum(v*residual(v) for v in m)

    s = zero(lambda t: -radial(t), D(0), D(1))
    b = root_b(s)
    assert 0 < b < 1 and 0 < s < 1
    a = (D(1), -nu)
    # Independent affine rows in the (1,p,c) basis.
    u = (-2*Z-s/2, D(0), Z)
    phi = (3*r+b-3*(2*r+b+s), -r, 2*r+b+s)
    w = tuple((v-z)/nu for v, z in zip(u, phi))
    g, R = [D(0), D(0)], [D(0), D(0)]
    deep = [False, False]
    for p, c in product(range(5), range(1, 5)):
        if p == c:
            continue
        y = 1 if c > p else -1
        feat = (1, p, c)
        pre = dot(u, feat), dot(w, feat)
        assert all(pre)
        z = tuple(max(t, D(0)) for t in pre)
        m = y*dot(z, a)
        beta = residual(m)/16
        assert (m < 0) == ((p, c) == (1, 2))
        if (p, c) == (4, 3):
            assert z[0] > 0 and nu*z[1] > 1+z[0] and z[1] > 100*z[0]
        for j in range(2):
            g[j] += y*beta*z[j]
            if z[j] > 0:
                R[j] += beta
            if m <= 1 and z[j] >= abs(a[j])/1000:
                deep[j] = True
    assert R[0] < D(1)/10000 and R[1] >= D(1)/32
    assert x/100 < R[0] < x and deep == [False, True]
    d = R[0]+nu**2*R[1]
    assert nu**2/d < 100*x**3
    assert max(map(abs, g)) < D("1e-35")
    return float(nu**2/d), float(max(map(abs, g)))


def local(rows, states, eta, B):
    """Check (5), (8) and the light-step angle comparison."""
    ell = min(w for _, _, w in rows)/(1+e)
    H = max(1., *(sqrt(norm2(s.a)) for s in states))
    K, gamma, delta, eps = 2, .35, .1, .05
    c0 = min(gamma, H**-2)
    C = 10*(1+4*K*K)*(1+1/eps)
    Cb = 10*(1+4*K*K)*(1+1/ell)
    counts = [0]*6
    light = []
    for s in states:
        a = s.a
        q, d, ag = norm2(s.g), s.W, dot(a, s.g)
        j = int(abs(a[1]) > abs(a[0]))
        l = 1-j
        M = abs(a[j])
        deep = [False, False]
        dcirc = 0.
        wrong = costly = False
        is_light = True
        for (_, y, _), z, beta in zip(rows, s.z, s.beta):
            m = y*dot(a, z)
            for h in range(2):
                deep[h] |= m <= 1 and z[h] >= delta*ell*abs(a[h])
                if z[h] >= gamma*abs(a[h]):
                    dcirc += a[h]**2*beta
            wrong |= m > 1 and y*a[j] < 0 and z[j] >= delta*ell*M
            costly |= m < 0 and abs(a[l])*z[l] > delta*d
            is_light &= m > 1 or max(z) == 0
        dstar = sum(v*v for v, h in zip(a, deep) if h)
        marked = M > 2*K*abs(a[l]) and not deep[j] and wrong and costly
        X0 = M*M if marked else 0.
        if is_light:
            assert ag >= s.R-1e-10
        b = d+q+(ag if is_light else sum(abs(v*h) for v, h in zip(a, s.g)))
        assert ag >= c0*dcirc-2*delta*d-eps*q-C*(dstar+X0)-1e-9
        assert b <= ag+Cb*(d+q+X0)+1e-9
        light.append(is_light)
        counts[0] += 1
        counts[1] += is_light
        counts[2] += wrong
        counts[3] += marked
    for i, s in enumerate(states):
        for k in range(i+1, len(states)):
            f = states[k]
            lhs = sum(4*(b-c)**2/w for (_, _, w), b, c in zip(rows, s.beta, f.beta))
            rhs = (sqrt(norm2(shifted(s.a, f.a, -1)))
                   * (sqrt(norm2(s.g))+sqrt(norm2(f.g)))
                   + 2*B**2*eta*(k-i)*H**2)
            assert lhs <= rhs+1e-8
            counts[4] += 1
            if light[i] and light[k]:
                # Keep the actual ratio of initial magnitude to later magnitude.
                error = sum(eta*sum(abs(x*y)*sum(beta for beta, z in zip(t.beta, t.z)
                                                 if z[j] > 0)
                                    for j, (x, y) in enumerate(zip(s.a, t.a)))
                            for t in states[i:k])
                assert dot(s.a, f.g) >= -B**2*f.R*error-1e-8
                counts[5] += 1
    return counts


def trajectories():
    rng = Random(5779)
    counts = [0]*6
    for L, eps, scale in product((4, 5, 6), (.2, 1.), (.1, 1., 12., 80.)):
        B = 2*L+1
        rows = [((1,p,c), 1 if p<c else -1, eps/L**2+(1-eps)*(c==L)/L)
                for p in range(L+1) for c in range(1,L+1) if p!=c]
        eta = .0005
        for rep in range(12):
            a = tuple(rng.gauss(0, 1) for _ in range(2))
            u = tuple(tuple(rng.gauss(0, scale) for _ in range(3)) for _ in range(2))
            if rep == 0:
                a = (1., -1.)
                u = ((0., -3., 3.), (0., 3., -3.))
            elif rep == 1 and L == 4:
                # A marked state on the original length-four grid.
                a = (1., -.05)
                u = ((-60.125, 0., 30.), (-1003.5, 60., 473.))
            states, _, _ = simulate(rows, scale, eta, a, u)
            batch = local(rows, states, eta, B)
            counts = [x+y for x, y in zip(counts, batch)]
    assert min(counts) > 0
    return counts


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    with localcontext() as ctx:
        ctx.prec = 90
        for r in (10, 16, 20):
            print("r, d*/d, largest absolute derivative", r, *obstruction(D(r)))
    print("states, light, wrong, X0, residual pairs, angle pairs", trajectories())
