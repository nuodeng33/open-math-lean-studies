"""Separate Laurent coefficient tests for TEN-ORBIT-44, over QQ."""

from flint import fmpq as Q
from flint import fmpq_poly as P

X = P([0, 1])
N = 40


def descending(x, n):
    return P([x[i] for i in range(n, -1, -1)])


def inverse(x):
    out = P([1])
    assert x[0] == 1
    for _ in range(6):
        out = (out * (2 - x * out)).truncate(N)
    return out


def power(x, n):
    return (x**n).truncate(N)


def add(dst, term, degree, c):
    for i in range(max(degree + 9, 0)):
        dst[degree - i] = dst.get(degree - i, Q(0)) + c * term[i]


def positive(series):
    return P([0] + [series.get(i, Q(0)) for i in range(1, 32)])


def binom(p, n):
    v = Q(1)
    for i in range(n):
        v *= (p - i) / (i + 1)
    return v


def logs(D, A):
    out = {}
    # The i-th power sum of the two complex leading roots obeys this recurrence.
    p0, p1 = 2, -2
    inv = inverse(D)
    for j in (1, 2, 3):
        f = {}
        if j == 1:
            add(f, D, 10, Q(1))
        if j == 2:
            add(f, D * A, 18, Q(1, 4))
        if j == 3:
            add(f, D * A**2, 26, Q(5, 32))
            add(f, D**3, 30, Q(-1, 6))
        add(f, A**j, 8 * j, -Q(1, 2 * j))
        p0, p1 = 2, -2
        for i in range(1, 4 * j + 5):
            # [q^i] log(1+2q+2q^2)=-p_i/i
            fac = Q(p1, i) * (-1) ** (i + j) * binom(Q(i, 4), i + j)
            add(f, power(A, i + j) * power(inv, i), 8 * j - 2 * i, fac)
            p0, p1 = p1, -2 * p1 - 2 * p0
        out[j] = f
    return out


def data(l, u, v, c, a, b, t, z, w, m=0, beta=0, eta=None):
    if eta is None:
        eta = -t
    L = X**4 + l * X**2 + m * X
    H = L**2 + L * (u * X**2 + v * X) + t * v * X**3 + c * L + a * X**2 + b * X
    K = L + t * X**2 + beta * X + z
    U = (eta * L + w) * H
    A = descending(U, 12) * inverse(descending(K, 4))
    return L, H, K, U, A.truncate(N)


def fourth(L, H, K, seed):
    # Make a target agreeing at drops 2,3,5 with H^4 L^3.
    Y = H**4 * L**3
    for j in range(4, 25):
        if j != 5:
            Y += X ** (44 - j) * Q(j + seed, 3)
    b = (descending(Y, 44) * inverse(descending(K, 4))).truncate(N)
    d = P([1])
    for j in range(1, N):
        d[j] = (b[j] - (d**4)[j]) / 4
    assert (d**4).truncate(N) == b
    return d


def coeffs(D, L, H, K, U, A):
    series = logs(D, A)
    B, V, W = [positive(series[i]) for i in (1, 2, 3)]
    C = V + B**2 / 2
    D3 = W + B * V + B**3 / 6
    F2 = 2 * K * (B**2 - C) + 2 * U * B
    F3 = 2 * K * (-(B**3) + 2 * B * C - D3) - 2 * U * (B**2 - C)
    P1 = 2 * B
    U1 = K * P1 + 2 * U
    T = H * L

    def red(F):
        ans = {}
        for G in [T * T, T * H, H * H, T * X**2, T * X, T, H * X**3, H * X**2, H * X]:
            i = G.degree()
            if i == 16:
                ans[17] = F[17]
            ans[i] = F[i]
            F = F - F[i] * G
        return ans

    def res(F):
        return (F % H)[7]

    return (
        series[1],
        (red(F2), red(2 * C), red(F3), red(U1)),
        (res(P1), res(C), res(F2), res(U1)),
    )


def run(seed):
    l, u, v, c, a, b, t, z, w = range(seed, seed + 9)
    args = l, u, v, c, a, b, t, z, w
    par = data(*args)
    L, H, K, _, _ = par
    D = fourth(L, H, K, seed)
    B0, (F2, G2, F3, U1), res = coeffs(D, *par)
    assert res[0] == 0 and F2[17] == res[3]
    assert U1[14] == 2 and not U1[13] and not U1[11] and not U1[9]
    for j in [3, 7]:
        d = D + X ** (10 + j)
        B1, (f2, g2, f3, u1), rr = coeffs(d, *par)
        assert B1[-j] - B0[-j] == 1 and B1[0] == B0[0] and u1 == U1
        if j == 7:
            assert f3[17] - F3[17] == 1 and rr == res and F2 == f2
        else:
            assert res[1] == rr[1]
            assert F2[13] == f2[13] and F2[11] == f2[11]
            assert G2[9] == g2[9] and F2[16] == f2[16]
            assert f2[9] - F2[9] == Q(t, 2)
    # Holding the high log constraints, change m and beta along their forced
    # B_3 direction. U1[11] and the residue are affine in those two labels.
    par = data(*args, m=-1, beta=-2)
    L, H, K, _, _ = par
    D = fourth(L, H, K, seed)
    _, (_, _, _, u1), res1 = coeffs(D, *par)
    assert res1[0] == 0 and u1[11] == -4
    print(
        "Seventeenth row, three free-label slopes and direct Laurent identities", seed
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for i in range(1, 4):
        run(i)
