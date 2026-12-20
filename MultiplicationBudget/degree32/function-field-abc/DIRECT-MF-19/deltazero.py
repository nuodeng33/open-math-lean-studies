"""Exact witness for the second family of cuts, including both determinants."""

from b_fifteen_orient import D, Q, X, jac, res, rows, upper, v0


def data(Y, A, B, z):
    k, ell, _chi, H, L, h, a, _K0 = upper(Y, A, B)
    U = X**4 + (A - k) * X**2 + (B - ell) * X
    p, q = A - 2 * k, B - 2 * ell
    u, x, y = z
    dH = u * U + x * X**2 + y * X
    J = L + a
    return H, L, U, h, p, q, J, dH


def mjet(Y, A, B, z, v):
    H, _L, U, _h, _p, _q, J, dH = data(Y, A, B, z)
    V = v[0] * X**2 + v[1] * X
    P = (H + dH) * J + V
    E = [J * U, J * X**2, J * X, X**2, X]

    def m(a):
        return res(Y * a, P**2)

    S = -m(J)
    L0 = res(Y, P)
    Lz = [-m(T) for T in E]
    C = -m(J**2) / 2
    Cz = [res(Y * J**2 * T, P**3) for T in E]
    return S, L0, Lz, C, Cz


def middle(Y, A, B, z):
    Lv = mjet(Y, A, B, z, v0([0, 0]))[2][3:]
    v = [-x / 2 for x in reversed(Lv)]
    _S, _L0, Lz, _C, _Cz = mjet(Y, A, B, z, v)
    assert not any(Lz[3:])
    return Lz[:3]


def new(Y, r):
    A, B, u, x, y, V1, V2, ep, rho, eta, xi = r
    z = [u, x, y]
    H, _L, _U, h, p, q, J, dH = data(Y, A, B, z)
    S, L0, Lz, C, Cz = mjet(Y, A, B, z, [V1, V2])
    n = [h, q, p]
    HH = [6 * h * u, -6 * y, -6 * x]
    s = [-j / 2 for j in HH]
    M = middle(Y, A, B, z)
    P = (H + dH) * J + V1 * X**2 + V2 * X
    Cz1 = [-res(Y * J * T, P**2) for T in (X**2, X)]
    return (
        [-t + xi * b for t, b in zip(M, s)]
        + [S]
        + [
            u0 + rho * n0 + ep * (l0 + rho * c0)
            for u0, n0, l0, c0 in zip(HH, n, Lz, Cz)
        ]
        + [l0 + rho * (c0 + ep * i) for l0, c0, i in zip(Lz[3:], Cz[3:], Cz1)]
        + [3 * sum(i * j for i, j in zip(n, z)) + 2 * ep * C, L0 - eta / rho]
    )


def test():
    A, B = D(1), D(1)
    z = v0([1, -1, -1])
    rho = D(-6)
    Y = X**32 + 3 * X**30 + 3 * X**29 + 12 * X**27
    _H, _L, _U, h, p, q, _J, _dH = data(Y, A, B, z)
    assert h == 2 and p == 1 and q == 1
    Y += mjet(Y, A, B, z, v0([0, 0]))[0] * X**19
    for i, test, n in [(18, 2, p), (17, 1, q), (15, 0, h)]:
        Y += (middle(Y, A, B, z)[test] - n) * X**i
    _S0, _L00, Lz, _C0, Cz = mjet(Y, A, B, z, v0([0, 0]))
    v = [-(ell + rho * c) / 2 for ell, c in zip(reversed(Lz[3:]), reversed(Cz[3:]))]
    _S, L0, Lz, _C, Cz = mjet(Y, A, B, z, v)
    eta = rho * L0
    xi = 2 / rho
    r = [A, B] + z + v + [D(0), rho, eta, xi]
    print("Y", Y)
    A1, B1 = D(Q(1, 2)), D(Q(1, 2))
    S1 = mjet(Y, A1, B1, v0([0, 0, 0]), v0([0, 0]))[0]
    print("opposite R", S1)
    assert S1
    assert S1 == Q(-229577, 24576)
    assert not any(new(Y, r))
    a = [i.x for i in r]
    det = jac(lambda r: new(Y, r), a)
    dety = jac(lambda v: new(Y + v[7] * X**15, v[:7] + [D(0)] + v[8:]), a)
    print("det,det_y", det, dety)

    def rg(ab):
        aa, bb = ab
        _H, _L, _U, h, p, q, _J, _dH = data(Y, aa, bb, z)
        R = mjet(Y, aa, bb, v0([0, 0, 0]), v0([0, 0]))[0]
        return [R, (h - 2 * p * q) / 6]

    detrg = jac(rg, [A.x, B.x])
    mm = middle(Y, A, B, [D(1, 1), D(-1, -1), D(-1, -1)])
    print("detRG", detrg, "W_deriv", mm[1].y - mm[2].y)
    assert dety == -216 * h.x * rho.x * detrg * (mm[1].y - mm[2].y)
    for ep0 in [1, 2, 3]:
        ep = D(ep0)
        raw = rows(Y, r[:7] + [1 / ep, 1 / (rho * ep**2), D(0), xi - 2 / ep])
        assert not any(raw[:4])
    assert det == Q(39795715383232787, 24576) and dety == -212223
    assert detrg == Q(1199, 144) and mm[1].y - mm[2].y == Q(-59, 6)
    for t in [-2, -1, 0, 1, 2]:
        mm = middle(Y, A, B, v0([t, -t, -t]))
        assert mm[1] - mm[2] == -14 * t * t + Q(109 * t - 25, 6)
    print("second-family determinants and W on five samples: PASS")


if __name__ == "__main__":
    test()
