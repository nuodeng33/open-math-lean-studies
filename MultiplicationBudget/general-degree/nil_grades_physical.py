"""Ordinary rational polynomial identities for both orders of X and X^2."""

from random import Random

from flint import fmpq as Q
from flint import fmpq_mat as M
from flint import fmpq_poly as P

from quartic_power_check import ACTIVE, SIXS, SLOTS, Form, W, model
from quartic_power_physical import free, gates

rng = Random(23822)
X = P([0, 1])


def pick():
    return Q(rng.choice([-7, -5, -3, -1, 1, 3, 5, 7]), 8)


def parameters(n):
    x = [pick() for _ in range(n - 7)]
    x[5] = 0
    root = pick()
    if n == 44:
        x[21] = root**2
    return x, root


def slots(Y, t, N, scales):
    out = []
    for j in range(12):
        Y, p = divmod(Y, t)
        out.extend([p[k] * N**j / f for k, f in scales])
    assert not Y
    return out


def physical(n, swap, want_high):
    s = 3 if n == 32 else 4
    k = n // 4
    a, b, c = pick(), pick(), pick()
    t = X**4 + a * X**2 + b * X + c
    L = rng.choice([Q(1, 2), Q(1), Q(3, 2), Q(3)])
    N = L**3
    tau = pick()
    Z = t / N
    f = tau / L**2
    if swap:
        U = f * X**2
        V = -b * f**2 * X
        scales = [(0, Q(1)), (2, f), (1, -b * f**2), (3, -b * f**3)]
        assert U**2 == V + f**2 * N * Z - a * f * U - c * f**2
        assert V**2 == b * b * f**3 * U
    else:
        U = f * X
        V = f**2 * X**2
        scales = [(0, Q(1)), (1, f), (2, f**2), (3, f**3)]
        assert U**2 == V
        assert V**2 == f**4 * N * Z - a * f**2 * V - b * f**3 * U - c * f**4
    W0 = U * V
    delta = s * tau**3 * (-b if swap else 1)
    x, root = parameters(n)
    h, r, j, q, v = x[:5]
    if want_high:
        D, A, J = pick(), pick(), pick()
    else:
        D, A, J = 0, 0, s
    d = (D - s * h) / Q(s - 1)
    e = (A - s * v) / Q(s - 1)
    w = h * v + (J + (s - 1) * d * e - D * A) / Q(s)
    H = Z**2 + h * Z * V + v * Z * U + w * W0
    T = (
        Z**3
        + (h + d) * Z**2 * V
        + (v + e) * Z**2 * U
        + (w + h * e + v * d) * Z * W0
        + r * Z * V
        + j * Z * U
        + q * W0
    )
    u0, u1 = (h + 1) / 2, (h - 1) / 2
    gate3 = (Z + u0 * V + (u0 * v - w) * U) * (Z + u1 * V + (w - u1 * v) * U)
    assert free(gate3 - H)
    ell = Z + d * V + e * U
    guard = w - h * e - v * d + 2 * d * e
    if not want_high:
        assert guard == 1 + (Q(10) if s == 3 else Q(77, 9)) * h * v

    def project(p):
        reduced = slots(p, t, N, scales)
        p = p - reduced[8] * H
        low = slots(p, t, N, scales)
        assert not any(low[7:])
        return [low[i] for i in (6, 5, 3)]

    mat = M(list(zip(*(project(P0 * ell) for P0 in [Z, V, U]), strict=True)))
    assert mat.det() == -guard
    z, lv, lu = mat.solve(M(3, 1, project(T - H * ell))).entries()
    gate4 = (H + z * Z + lv * V + lu * U) * ell
    dif = gate4 - T
    assert free(dif - slots(dif, t, N, scales)[8] * H)

    def add(i, ls):
        return sum(x[i + j] * q0 for j, q0 in enumerate(ls))

    E = [Z, V, U, P([1])]
    if n == 32:
        K = H + add(11, E)
        A0 = T + add(6, [H] + E)
        B0 = add(15, [H] + E)
        Y = (K * (A0 - B0) + add(20, E)) * (A0 + B0) + x[24] * K
    else:
        R = [H, Z, V, U]
        A0 = T + add(6, R)
        B0 = H + add(10, R[1:])
        C0 = add(13, R)
        D0 = add(17, R)
        u0 = (A0 + C0 + root * (B0 + D0)) * (A0 - C0 + root * (B0 - D0))
        u1 = (A0 + C0 - root * (B0 + D0)) * (A0 - C0 - root * (B0 - D0))
        G0 = (u0 - u1) / (4 * root)
        old = [T, H] + E
        F = (u0 + u1) / 2 + x[22] * G0 + add(23, old)
        G = G0 + add(29, old)
        Y = F * G + x[35] * T + x[36] * H
    yy = slots(Y, t, N, scales)
    assert not any(yy[n + 1 :])
    assert [yy[i] for i in (n, n - 1, n - 2, n - 3, n - 5)] == [1, 0, D, A, J]
    if not want_high:
        Y *= N**k
        assert Y[n] == 1 and not Y[n - 1]
        assert Y[n - 2] == k * a and Y[n - 3] == k * b
        # The sample has arbitrary lower parameters, including slot n-4.
        assert Y[n - 4] == k * c + k * (k - 1) * a**2 / 2 + N * yy[n - 4]
        assert Y[n - 5] - (k - 1) * Y[n - 2] * Y[n - 3] / k == delta


def limit(n):
    k = n // 4
    s = 3 if n == 32 else 4
    x, root = parameters(n)
    rr = model(x, (0, 0, 0), lead=1)
    indices = SIXS if n == 32 else SLOTS
    E = []
    for a in range(k + 1):
        Z = P([a])
        out = gates(Z, X, x, root, (0, 0, 0), 0, (0, 0, s), False)
        pred = (
            Z**k
            + s * Z ** (k - 2) * X**3
            + sum(
                u * Z ** (i // 4) * X ** (i % 4)
                for i, u in zip(indices, rr, strict=True)
            )
        )
        diff = (out - pred) % (X**4)
        E.append(diff)
        assert diff.degree() <= 2
        if a > 1:
            assert diff - E[0] == a * (E[1] - E[0])
    assert (E[1] - E[0]).degree() <= 0

    z = [Form(W * a.numerator // a.denominator) for a in x]
    out, J = model(z, (0, 0, 0), True, lead=1)
    for v, u in zip(out, rr, strict=True):
        assert abs(v.p[0] - W * u) <= v.e
    for m, i in enumerate(ACTIVE if n == 44 else [j for j in range(25) if j != 5]):

        def value(q, i=i):
            y = x.copy()
            y[i] += q
            return model(y, (0, 0, 0), lead=1)

        for row, a, b, c, d in zip(J, *map(value, (-2, -1, 1, 2)), strict=True):
            dy = (a - 8 * b + 8 * c - d) / 12
            assert abs(row[m].p[0] - W * dy) <= row[m].e


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for n in (32, 44):
        for swap in (False, True):
            for high in (False, True):
                for _ in range(32):
                    physical(n, swap, high)
        for _ in range(5):
            limit(n)
        print(
            n,
            "128 exact physical products in both orders, five slot maps,",
            5 * (n - 8) ** 2,
            "derivatives",
        )
