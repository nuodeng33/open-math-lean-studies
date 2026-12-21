"""Independent exact tests of LOG-ACTION.md. Requires python-flint."""

from itertools import product
from math import comb

from flint import fmpq as q
from flint import fmpq_mat as mat
from flint import fmpq_poly as poly

if not __debug__:
    raise RuntimeError("enable assertions")

X = poly([0, 1])
I = X**0
E = [I, X, X**2, X**4]


def res(P, G):
    n = G.degree()
    assert n > 0 and G[n] == 1
    return (P % G)[n - 1]


def action(Y, G):
    # g(t)=t^20 G(1/t). Compute t(log g)' by coefficient division.
    assert Y.degree() == 44 and G.degree() == 20 and G[20] == 1
    g = [G[20 - i] for i in range(21)]
    a = [q(0)]
    for i in range(1, 46):
        tail = sum(g[m] * a[i - m] for m in range(1, min(i, 20) + 1))
        a.append((i * g[i] if i <= 20 else 0) - tail)
    return sum(Y[i] * a[i + 1] / (i + 1) for i in range(45))


def dot(u, b):
    return sum(c * v for c, v in zip(u, b, strict=True))


def shift_check(Y, G, R, j, theta, h, a0):
    # Any base point is permitted for the translation identities.
    base = action(Y, G)
    b = [R, *E]
    v = mat([[res(Y * u, G)] for u in b])
    J = mat([[res(Y * u * w, G**2) for u in b] for w in b])
    assert J[1, 1] == 0 and J[1, 0] == j - 2 * theta
    assert res(Y * R**3, G**3) == h * a0
    assert res(Y * R**2, G**3) == 0
    # Changes start at drop 12. This grid determines a cubic in five variables.
    count = 0
    for coords in product(range(4), repeat=5):
        if sum(coords) > 3:
            continue
        w = mat([coords]).transpose()
        val = (w.transpose() * v - w.transpose() * J * w / 2)[0, 0]
        val += q(coords[0] ** 3, 3) * h * a0
        assert action(Y, G + dot(coords, b)) - base == val
        count += 1
    assert count == 56
    # On the recovered graph the remaining derivative must be (7).
    Q = mat([[J[i, j] for j in range(1, 5)] for i in range(1, 5)])
    c = mat([[J[i, 0]] for i in range(1, 5)])
    ell = mat([[v[i, 0]] for i in range(1, 5)])
    assert Q.det()
    q1 = -J[0, 0] + (c.transpose() * Q.inv() * c)[0, 0]
    q0 = v[0, 0] - (c.transpose() * Q.inv() * ell)[0, 0]

    def trial(s):
        u = Q.solve(ell - c * s)
        Z = G + R * s + dot(u.entries(), E)
        assert all(res(Y * x, Z) == 0 for x in E)
        assert res(Y * R, Z) == h * a0 * s * s + q1 * s + q0
        return Z

    for s in (q(-2), q(0), q(5, 3)):
        trial(s)
    # Independent two-variable elimination, allowing theta nonzero.
    k = j - 2 * theta
    assert k
    s = v[1, 0] / k
    b0 = (v[0, 0] - J[0, 0] * s + h * a0 * s * s) / k
    Z = G + s * R + b0
    assert res(Y, Z) == res(Y * R, Z) == 0
    print(
        "56 cubic nodes, five-coordinate reduction and two-coordinate guard verified."
    )
    print("det Q =", Q.det(), "quadratic =", h * a0, q1, q0)
    return Q.det(), q1, q0, trial


def moving_heads():
    # Specify the Laurent fourth root through row -5 independently of (1).
    L = X**4 + 2 * X**2 - X
    H0 = X**8 + 3 * X**6 - 2 * X**5 + 4 * X**4 + X**3 + 2 * X**2 - X
    Z5 = X**5 * (H0 + 3) + 2 * X**4 - X**3 + 3 * X**2 + 5 * X + 4  # X^5 times Z
    Y0 = Z5**4 * L**3 // X**20
    h = res(H0, L)
    eta = res(Z5, X**5) / h
    xi = 4 * res(Z5 * L, X**5) / h + 2 * eta**2 / 3
    psi = H0 // L
    psi -= psi[0]
    assert psi == X**4 + X**2 - X

    def chart(z):
        a, r, A, B, T0 = z[:5]
        theta0 = A * X**2 + B * X
        H = H0 - (eta + r / 4) * psi + theta0 / 4
        n = (4 * eta - a) / 3
        j = h * (xi + a * a / 3 - 3 * r * r / 8) + 3 * A * B / 4
        D = dot(z[5:], [H * b for b in E] + [X**i for i in range(7)])
        G = (
            H * H * (L + r + n)
            - H * L * theta0
            - r * h * H * X**3
            + D
            + (T0 + j) * X**7
        )
        return H, G, j, H + r * psi - theta0

    z = list(map(q, [2, -3, 4, -2, 5, 1, 2, 3, -2, -1, 5, 3, 1, -2, 3, -1]))
    a, r, A, B, T0 = z[:5]
    H, G, j, R = chart(z)
    theta = T0 + j
    assert theta and h and j and j - 2 * theta
    wT, wH, s1, s2, s3 = 3, -1, 4, 5, 7
    rem = (
        wT * H * L
        + wH * H
        + 1
        + X
        - X**2
        + 2 * L
        + s1 * L * X**2
        + s2 * L * X
        + s3 * X**3
    )
    Y = (Y0 // G) * G + rem
    assert (Y - Y0).degree() < 20 and Y % G == rem
    assert res(Y * R, G**2) == j - 2 * theta
    low = (Y * H) // (G**2) - A * L * X**2 - B * L * X - r * h * X**3
    for b in [H * L, H, *E[::-1]]:
        low -= low[b.degree()] * b
    assert not low
    n = (4 * eta - a) / 3
    rhs = [
        (h * (2 * a + n) * wT - h * wH - s3) / 3,
        q(s3, 2),
        q(-s2, 2),
        q(-s1, 2),
        wT,
    ] + [0] * 11
    # On each line G varies cubically at most, starting at drop 4,
    # so the action restricted to the line has degree at most 33.
    weights = [q((-1) ** (i + 1) * comb(33, i), i) for i in range(1, 34)]
    value = action(Y, G)
    for idx in range(16):
        deriv = q(0)
        for i, coeff in enumerate(weights, start=1):
            u = z.copy()
            u[idx] += i
            deriv += coeff * (action(Y, chart(u)[1]) - value)
        assert deriv == rhs[idx]
    print(
        "Moving heads: all 16 derivatives verified, h =", h, "theta =", theta, "j =", j
    )
    _, _, q0, _ = shift_check(Y, G + 2 * R + X**4 - X**2 + 1, R, j, theta, h, a)
    assert q0


def true_example():
    L, H = X**4, X**8 + X**3
    T = H * L
    P = (T + H) * (T - H)
    G = (T - H / 2 + L) * (T + 3 * H / 2) - P
    Y = P * G
    assert G == H * H * (L + q(5, 4)) - H * X**3 + q(3, 2) * T
    R = H + L
    h, a, j = q(1), q(-1, 2), q(-15, 16)
    assert res(Y * R, G**2) == j
    assert [res(P * X**i, G) for i in range(1, 5)] == [0, 0, q(-15, 16), 1]
    det, q1, q0, trial = shift_check(Y, G, R, j, 0, h, a)
    assert det == q(225, 256) and not q0 and q1 == q(845, 512)
    assert trial(q(0)) == G
    alt = trial(-q1 / (h * a))
    assert (Y % alt).degree() == 16 and res(Y // alt, H) == 0
    assert res(Y * R, alt**2) == j and res(alt, H) == 0
    assert -q1 / (h * a) == q(845, 256)
    print(
        "True example: second stationary coordinate",
        -q1 / (h * a),
        "remainder degree there",
        (Y % alt).degree(),
    )


if __name__ == "__main__":
    moving_heads()
    true_example()
