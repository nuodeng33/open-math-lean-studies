"""Finite checks for CLOCK-EXCURSIONS.md. Uses fixed activity only."""
from math import exp, expm1, log, log1p
from random import Random
from verify_o8_residual_clock import dot, shifted, norm2, simulate, residual_factor

rng = Random(410683)


def softplus(x):
    return max(x, 0)+log1p(exp(-abs(x)))


def value(margins, weights):
    K = 1/min(weights)
    loss = sum(w*softplus(-m) for w, m in zip(weights, margins))
    p = -expm1(-K*loss)
    psi = -loss-log(p)/K
    q = tuple(w*residual_factor(m)/p for w, m in zip(weights, margins))
    return p, psi, q


def gap(a, b, weights):
    _, first, q = value(a, weights)
    _, second, r = value(b, weights)
    D = first-second+dot(q, shifted(b, a, -1))
    tol = 1e-9*(1+abs(first)+abs(second))
    assert D >= -tol
    for x, y in zip(q, r):
        if x >= y > 0:
            assert D >= x*(log(x)-log(y))-x+y-tol
    return D


def variations():
    cases = 0
    for _ in range(1500):
        w = [rng.randint(1, 100) for _ in range(rng.randint(1, 7))]
        w = [t/(1+sum(w)) for t in w]
        for scale in (0, 1, 10, 200):
            a = tuple(rng.uniform(-2, 2)+rng.uniform(0, scale) for _ in w)
            b = tuple(rng.uniform(-2, 2)+rng.uniform(-scale, scale) for _ in w)
            gap(a, b, w)
            cases += 1
    return cases


def path(rows, states, eta, L):
    I = [i for i, z in enumerate(states[0].z) if max(z) > 0]
    if not I:
        return 0, 0
    weights = [rows[i][2] for i in I]
    masks = lambda t: tuple(tuple(x > 0 for x in z) for z in t.z)
    p, x, d, margins = [], [], [], []
    for t in states:
        if masks(t) != masks(states[0]):
            break
        m = tuple(rows[i][1]*dot(t.z[i], t.a) for i in I)
        margins.append(m)
        p.append(value(m, weights)[0])
        x.append(t.a+t.u[0]+t.u[1])
        velocity = list(t.g)
        for j in range(2):
            for r in range(3):
                velocity.append(t.a[j]*sum(y*b*row[r] for (row, y, _), b, z
                                           in zip(rows, t.beta, t.z) if z[j] > 0))
        d.append(tuple(velocity))
    P = sum(p)
    center = tuple(dot(col, p)/P for col in zip(*x))
    y = [shifted(point, center, -1) for point in x]
    y.append(shifted(y[-1], d[-1], eta))
    B = 2*L+1
    energy = sum(q*norm2(w) for q, w in zip(p, y))
    V = sum(map(norm2, d))
    n = len(p)
    total = sum(p[i]*p[j]*gap(margins[i], margins[j], weights)
                for i in range(n) for j in range(n))/P
    linear = -sum(dot(a, b) for a, b in zip(d, y))
    assert abs(linear-(norm2(y[0])-norm2(y[-1]))/(2*eta)-eta*V/2) <= 1e-7
    assert abs(total-linear) <= 2*B*energy+1e-7
    for stop in range(1, n+1):
        A = sum(p[:stop])
        l = sum(dot(d[i], y[i]) for i in range(stop))
        rem = dot(tuple(map(sum, zip(*d))),
                  tuple(dot(col, p[:stop]) for col in zip(*y[:stop])))/P
        rhs = rem+A*linear/P+4*B*energy
        assert l <= rhs+1e-7
        assert norm2(y[stop]) <= norm2(y[0])+2*eta*rhs+eta*eta*V+1e-7
    return n*n, n


def run():
    answers = []
    eta = .001
    for L in (4, 6):
        rows = [((1, p, c), 1 if c > p else -1, 1/L**2)
                for p in range(L+1) for c in range(1, L+1) if c != p]
        for _ in range(50):
            a = tuple(rng.uniform(-5, 5) for _ in range(2))
            u = tuple(tuple(rng.uniform(-1, 1) for _ in range(3)) for _ in a)
            states = simulate(rows, 1, eta, a, u)[0]
            answers.append(path(rows, states, eta, L))
    return tuple(map(sum, zip(*answers)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("margin pairs", variations())
    print("logistic pairs and prefix telescopes", run())
