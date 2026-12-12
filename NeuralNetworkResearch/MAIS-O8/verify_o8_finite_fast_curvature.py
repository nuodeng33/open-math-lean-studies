"""Finite checks for FINITE-FAST-CURVATURE.md. Run with SymPy and mpmath."""
from itertools import product

import mpmath as mp
import sympy as sp


def central():
    """Compute the q=3 correction by solving the cyclic filter exactly."""
    mu, gamma = sp.symbols("mu gamma")
    alpha = sp.Rational(2, 3)
    nu = alpha * (1 - alpha) / 2
    x = sp.Integer(0)
    phi, after = [], []
    for bit in (1, 0, 1):
        c = alpha - bit
        phi.append(c * x + nu)
        x += c
        after.append(x)
    assert x == 0 and sum(after) == 0
    assert sum((3 - i) * z for i, z in enumerate(after)) == -sp.Rational(1, 3)
    shift = sp.Matrix([[0, 1, 0], [0, 0, 1], [1, 0, 0]])
    filt = (shift - mu * sp.eye(3)).inv() * sp.Matrix(phi)
    psi = sp.Matrix(phi) + (mu - 1) * gamma * filt
    coeff = sp.cancel(27 * sp.Matrix(after).dot(psi))
    assert sp.cancel(coeff + 2 + gamma * (1 - mu) * (1 + 2 * mu)
                     / (1 + mu + mu**2)) == 0
    assert sp.cancel(coeff.subs(gamma, 1) + 3 * (1 + mu)
                     / (1 + mu + mu**2)) == 0


def slow_slice(t, theta, sigma_scale, slope):
    """Exact positive pivots of the one-step quadratic defect."""
    eta = sp.Rational(1, 2**28)
    v = sp.Matrix([2 * t, 1 - t**2]) / (1 + t**2)
    assert v.dot(v) == 1
    G = theta * sp.eye(2) + (sigma_scale * eta - theta) * v * v.T
    base = sp.zeros(6, 2)
    base[0, 0], base[3, 1] = sp.Rational(1, 2), 2
    K = base.copy()
    K[1, 0] = slope * base[0, 0]
    u = base * v
    W = u / u.dot(u)
    J, D = 1024, 800
    cross = J * eta * v * W.T / 2
    form = (-sp.eye(2)).row_join(cross).col_join(cross.T.row_join(sp.eye(6)))
    step = (sp.eye(2) - G).row_join(eta * K.T).col_join(
        (eta * K).row_join(sp.eye(6)))
    defect = step.T * form * step - (1 - D * eta**2) * form
    for _ in range(8):
        pivot = defect[0, 0]
        assert pivot > 0
        defect = defect[1:, 1:] - defect[1:, :1] * defect[:1, 1:] / pivot


def dyadic(power, theta, sigma_scale, weak):
    """Test (10)-(12) using powers of P and fresh eigenbases at each level."""
    eta = mp.mpf(2)**(-power)
    small = mp.mpf(2)**(-weak)
    v = mp.matrix([small, mp.sqrt(1 - small**2)])
    G = theta * mp.eye(2) + (sigma_scale * eta - theta) * v * v.T
    P = mp.eye(4)
    for i, j in product(range(2), repeat=2):
        P[i, j] -= G[i, j]
    P[0, 2] = P[2, 0] = -eta / 2
    P[1, 3] = P[3, 1] = -2 * eta
    eig, basis = mp.eigsy(P)
    d = 1 - eig[1]
    assert abs(eig[0]) < mp.mpf("0.95") and eta / 3 < d < 6 * eta
    assert eig[2] > 1
    N, block, normal = 1, P, mp.mpf(1)
    a = b = mp.matrix([-eta / 8, 0, 0, 0])
    levels = 0
    while N * d <= mp.mpf(1) / 64:
        assert mp.norm(b) < eta
        assert mp.norm(block - P**N) + abs(normal - 1) < 2 * N * eta**2
        if N >= 2:
            assert mp.norm(basis[:, 1:].T * b) < 4 * eta**2
            vals, vecs = mp.eigsy(block)
            assert abs(vals[1] - eig[1]**N) < N * eta**2
            assert normal - vals[1] > N * d / 2
            for k in (1, 2):
                gap_sum = sum(mp.fdot(vecs[:, j], b)**2 / abs(vals[j] - vals[1])**k
                              for j in (0, 2, 3))
                assert gap_sum < 64 * eta**2
            levels += 1
        delta = normal * mp.eye(4) - block
        block, a, b, normal = (block * block - a * b.T, -delta * a, delta * b,
                               normal**2 - mp.fdot(a, b))
        N *= 2
    return levels


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    central()
    r = sp.Rational
    cases = list(product((r(1, 2**30), r(1, 3), r(1, 2)),
                         (r(1, 16), 1, r(31, 16)), (0, 4), (0, 1, r(-3, 2))))
    for args in cases:
        slow_slice(*args)
    print("Exact central coefficient and slow slice defects", len(cases))
    mp.mp.dps = 100
    cases = product((16, 32), (mp.mpf(1) / 8, 1, mp.mpf(15) / 8), (0, 4), (1, 40))
    counts = [dyadic(*args) for args in cases]
    print("Dyadic spectral examples", len(counts), "doubled levels", sum(counts))
