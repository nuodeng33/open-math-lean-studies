"""Boundary of the ordered B source at ell=0.
Independent of numerical root approximations. Sampled identities are
cross-checks. Polynomial degree bounds and the saturated parameter range
are justified in B-ELL-WALL.md.
"""

from itertools import pairwise

from b_fifteen_orient import D, Q, X, jac, res, rows, upper, v0
from flint import fmpq_mat as Mat
from flint import fmpq_poly as PP


def pole_coefficients(Y, A, alpha):
    B = Y[29] / 3
    k, l, _chi, H, L, h, a, K0 = upper(Y, A, B)
    assert not l
    K = X**2 + k / 2
    j0 = L + a
    J = j0 - alpha / 2
    Delta = Y - H**3 * j0**2
    R = res(Y, H**2)
    M = res(Delta * K, (H * j0) ** 2)
    N = res(Delta * K, H**2 * j0)
    W = res(H * K, j0)
    e = (M + alpha * W + 3 * B * alpha**2 / 4) / 2
    g = N - alpha * M / 2 - 3 * W * alpha**2 / 4 - 5 * B * alpha**3 / 8
    P = H * J + e * X
    S = h * (K0 - alpha**2 / 4)
    assert not res(Y * K, P**2)
    assert res(Y * J * K, P**2) == g
    assert S == -res(Y * J, P**2)
    assert res(Y * J**2, P**2) == R
    kk = k**2 / 4 - a + alpha / 2
    return [h, a, W, M, N, e, K0, R, g, S, -kk * h * alpha, -R + kk * h * alpha**2]


def base(Y, r):
    # r = (A,alpha,e,epsilon,Zu,Zx,Zy,w,T,L,xi) with z = epsilon Z.
    # First three equations use xi, not its reciprocal. All eleven are
    # regular at epsilon=0. The reduced w equation is G_u-B G_y=0.
    A, alpha, e, ep, z0, z1, z2, w, T, L, xi = r
    B = (Y[29] - 2 * ep * L) / 3
    k, ell, _chi, H, L0, h, a, _K0 = upper(Y, A, B)
    assert ell == ep * L
    pos = [X**4 + (A - k) * X**2 + (B - ell) * X, X**2, X]
    K = X**2 + k / 2
    J = L0 + a - alpha / 2
    q = B - 2 * ell
    DH = ep * (z0 * pos[0] + z1 * pos[1] + z2 * pos[2])
    P0 = (H + DH) * J + e * X
    P = P0 + w * J + T

    def m(p, n=2):
        return res(Y * p, P0**n)

    gradz = [J * i for i in pos]
    # original at V1=0, w=0
    sc0 = rows(
        Y, [A, B, ep * z0, ep * z1, ep * z2, D(0), e, D(0), D(0), h * alpha, D(0)]
    )
    sd = [3 * h * z0, -3 * z2, -3 * z1]
    cc = [
        ep * val - alpha * ui - xi * d0 for val, ui, d0 in zip(sc0, [q, D(0), D(1)], sd)
    ]
    S = sc0[3]
    g = []
    for i, j in enumerate(gradz):
        gt = (
            2 * m(K * j, 3) * T
            - 3 * int(i == 2) * w**2
            + 2 * m(J * K * j, 3) * w
            - m(K * j)
        )
        g.append(sd[i] - L * m(X * j, 3) + gt + ep * res(Y * j, P))
    g.append(
        -L
        + S
        + ell * m(X)
        - (k * k / 4 - a + alpha / 2) * alpha * h
        + ep * res(Y * K, P)
    )
    g.append(2 * T + 2 * w * m(J * K * X, 3) - m(K * X) + ep * res(Y * X, P))
    g.append(-6 * ep * z2 * w - m(J * K) + ep * res(Y * J, P))
    g.append(-m(K) + ep * res(Y, P))
    return cc + [S] + g


def old(Y, r):
    A, alpha, e, ep, z0, z1, z2, w, T, L, xi = r
    B = (Y[29] - 2 * ep * L) / 3
    k, _ell, _chi, _H, _L0, h, _a, _K0 = upper(Y, A, B)
    vals = rows(
        Y,
        [
            A,
            B,
            ep * z0,
            ep * z1,
            ep * z2,
            1 / ep,
            e,
            w,
            T + k / (2 * ep),
            alpha * h,
            xi / ep**2 - 2 * w,
        ],
    )
    vals[7] = vals[7] + k * vals[10] / 2
    return [g * (ep if j != 3 else 1) for j, g in enumerate(vals)]


def cleared_flag(Y, A):
    B = Y[29] / 3
    k, _l, _chi, H, L, h, a, K0 = upper(Y, A, B)
    K = X**2 + k / 2
    Z = X**4 + (A - k) * X**2 + B * X
    d = 2 * a / 3
    I = H + d * Z
    p = res(Y, (I * L) ** 2) / 3
    n = res(Y, I**2 * L)
    M0 = res(Y * K, (I * L) ** 2)
    N0 = res(Y * K, I**2 * L)
    W0 = res(I * K, L)
    V = res(L * K * Z**2, I)
    J1 = res(Y * K * Z, I**3 * L)
    W = W0 - 5 * B * d / 2
    M = M0 - 3 * d * W0 + 15 * B * d**2 / 4
    N = N0 + d * M0 / 2 + (3 * V + 9 * W0 / 4) * d**2 + 5 * B * d**3 / 8
    coeffs = pole_coefficients(Y, A, D(0))
    assert p == d * h and K0 == -n / h - 3 * d * d / 4
    assert W0 == -V and J1 == M0 and W == coeffs[2]
    assert M == coeffs[3] and N == coeffs[4]
    C = (
        h**3 * N0
        + h**2 * p * M0 / 2
        + (3 * V + 9 * W0 / 2) * p**2 * h
        - 5 * B * p**3
        + 3 * h**2 * W0 * n
        - 15 * B * p * h * n / 2
    )
    D0 = h * M0 / 2 - 3 * p * W0 / 2 - 5 * B * n / 2
    assert C == h**3 * (N - 3 * W * K0)
    assert D0 == h * (M / 2 + 5 * B * K0 / 2)
    return [p, n, M0, N0, W0, V, C, D0, h]


def interp(samples):
    q = list(samples)
    b = PP([1])
    z = PP()
    i = 0
    while any(q):
        z += q[0] * b
        q = [j - t for t, j in pairwise(q)]
        b = b * PP([-i, 1]) / (i + 1)
        i += 1
    return z


def coefficients_at(Y, A):
    # Interpolation data for the single-variable flag eliminant.
    p, n, M0, N0, W0, V, C, D0, h = cleared_flag(Y, A)
    assert W0 + V == 0
    K = -4 * h * n - 3 * p * p
    B = Y[29] / 3
    _k, el, _chi, _H, _L, _hh, _a, _K0 = upper(Y, A, B)
    assert not el
    R = pole_coefficients(Y, A, D(0))[7]
    return [o.x for o in (p, n, M0, N0, W0, C, D0, h, K, R * h**3)]


def instance(Y):
    Y -= Y[15] * X**15
    F = [coefficients_at(Y, D(i)) for i in range(15)]
    p, _n, _M, _N, _W, C, D0, h, K, R = map(interp, zip(*F))
    B = (Y[29] / 3).x
    k = PP([Y[30].x, -3]) / 2
    Z = C * C - K * h**2 * D0**2
    num = -R * D0 + ((k**2 * h**2 / 4 - 3 * h * p / 2) * D0 + C / 2) * K
    den = h**3 * D0
    assert (
        Z.degree() == 18 and Z.leading_coefficient() == Q(2360115625, 47775744) * B**8
    )
    assert K.leading_coefficient() == -Q(35, 24) * B**2
    assert Z.gcd(K * h * D0 * Z.derivative()) == 1
    g, s, _q = den.xgcd(Z)
    c = (num * s) % Z
    assert g == 1
    assert Mat([[(c**i % Z)[j] for j in range(18)] for i in range(18)]).rank() == 18
    print("flag polynomial: degree 18, guards, distinct, height rank 18 PASS")
    return Z, h, K, C, D0, num, den


def adjust(Y, A, al):
    c = pole_coefficients(Y, A, al)
    Y = Y + c[9] * X**19
    c = pole_coefficients(Y, A, al)
    Y = Y - c[8] * X**17
    c = pole_coefficients(Y, A, al)
    Y = Y + c[11] * X**15
    c = pole_coefficients(Y, A, al)
    assert not any(c[8:10] + [c[11]])
    return Y


def lin(Y, r, idx, which):
    xx = [v for v in r]
    mm = []
    for k in range(len(idx) + 1):
        ss = [D(o.x) for o in xx]
        if k:
            ss[idx[k - 1]] = D(xx[idx[k - 1]].x, 1)
        vv = base(Y, ss)
        if k:
            mm.append([vv[i].y for i in which])
        else:
            right = Mat([[-vv[i].x] for i in which])
    sol = Mat(mm).transpose().solve(right)
    for i, j in enumerate(idx):
        xx[j] += sol[i, 0]
    return xx


def select(Y, A, al, w):
    ds = pole_coefficients(Y, A, al)
    q = Y[29] / 3
    r0 = [A, al, ds[5]] + v0([0] * 4) + [w, D(0), ds[10], D(0)]
    r = lin(Y, r0, [8], [8])
    a, b, c = base(Y, r)[4:7]
    assert not b
    return a - q * c, c, r


def fix(Y, A, al, w):
    f, _c, r = select(Y, A, al, w)
    assert not f
    rr = lin(Y, r, [4, 5, 6], [4, 5, 6])
    rr = lin(Y, rr, [10], [0])
    assert not any(base(Y, rr))
    return rr


def height_differential(Y, r):
    a = [s.x for s in r]

    def sub(s):
        return base(Y + s[3] * X**15, s[:3] + [D(0)] + s[4:])

    d0 = jac(lambda v: base(Y, v), a)
    d1 = jac(sub, a)
    return d0, d1, -d0 / d1


def values(Y, A, al, w):
    u = select(Y, A, al, D(w))
    y = Y + u[0] * X**13
    pt = fix(y, A, al, D(w))
    return [u[0], u[1], height_differential(y, pt)[2]]


def slope_polynomials(Y, A, al):

    a = [values(Y, A, al, i) for i in range(7)]
    return [interp([x.x if hasattr(x, "x") else x for x in row]) for row in zip(*a)]


def check_pair(Y):
    A = D(1)
    al = D(2)
    Y = adjust(Y, A, al)
    Y += select(Y, A, al, D(0))[0] * X**13
    assert Y[19] == Q(-925, 12) and Y[17] == Q(-17473, 216)
    assert Y[15] == Q(-373, 18) and Y[13] == Q(3147145, 432)
    m = select(Y, A, al, D(1))[0]
    n = select(Y, A, al, D(-1))[0]
    w = -(m - n) / (m + n)
    assert w == Q(1141, 12)
    for b, r0 in [
        (D(0), Q(479380781345441, 6731224416)),
        (w, Q(-1643679805126529, 3365612208)),
    ]:
        pt = fix(Y, A, al, b)
        out = height_differential(Y, pt)
        assert out[2] == r0
        for i in (3, 5, 6):
            assert height_differential(Y + X**i, pt)[2] - out[2] == int(i == 5)
        print("w", b.x, "height derivative", out[2])
    print("two real branches with different derivatives PASS")


def run():
    Y = X**32 + 3 * X**30 + 3 * X**29 + 9 * X**27 + 7 * X**23 + X**16
    for i in range(1, 4):
        r = v0([i, 3, -1, 2, 5, -1, 6, 3, -4, -1, -3])
        for v1 in (Y, Y + X**5 - 4 * X**14 + 3 * X**15 + X**28 + 3 * X**24):
            assert base(v1, r) == old(v1, r)
    print("six comparisons with the ordered B equations PASS")
    instance(Y)
    check_pair(Y)
    for i in [-3, -2, 2, 3]:
        A = D(1)
        al = D(1 + i)
        H = Y + 3 * (i - 1) * X**29 + 4 * X**27 + X**25 + X**28
        y = adjust(H, A, al)
        sy, gy, sl = slope_polynomials(y, A, al)
        assert (sy.degree(), gy.degree(), sl.degree()) == (2, 2, 3)
        assert (sy[2], gy[2], sl[3]) == (3 * i, -3, -2 * i)
        zz, tt, mm = slope_polynomials(y + 7 * X**5 + 4 * X**10 + 9 * X**14, A, al)
        assert zz == sy and tt == gy and (mm - sl).degree() == 0
    print("height cubic and low translations on four rational fibres PASS")


if __name__ == "__main__":
    run()
