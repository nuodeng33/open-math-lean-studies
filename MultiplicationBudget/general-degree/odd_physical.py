"""Independent symbolic gate checks and exact directional derivatives for odd_ball."""

from math import comb

import sympy as sp
from flint import fmpq

import odd_ball


def plus(*terms):
    ans = {}
    for a, p in terms:
        for j, b in p.items():
            ans[j] = ans.get(j, 0) + a * b
    return ans


def product(p, q, tau=0, rho=0, cut=0):
    ans = {}
    for i, b in p.items():
        for j, c in q.items():
            k = i + j
            if k < cut:
                continue
            if i % 2 and j % 2:
                ans[k] = ans.get(k, 0) + tau * b * c
                if k >= 2 + cut:
                    ans[k - 2] = ans.get(k - 2, 0) + rho * b * c
            else:
                ans[k] = ans.get(k, 0) + b * c
    return ans


def gate():
    h, v, w, d, e, b, j, k, tau, rho = sp.symbols("h v w d e b j k tau rho")
    H = {8: 1, 6: h, 5: v, 3: w}
    T = {12: 1, 10: h + d, 9: v + e, 7: w + h * e + v * d, 6: b, 5: j, 3: k}
    L = {4: 1, 2: d, 1: e}
    alpha = (h + 1) / 2
    delta = (h - 1) / 2
    X = {4: 1, 2: alpha, 1: alpha * v - w}
    Y = {4: 1, 2: delta, 1: w - delta * v}
    raw = product(X, Y, tau, rho)
    diff = plus((1, raw), (-1, H))
    assert not any(sp.expand(x) for n, x in diff.items() if n not in (0, 1, 2, 4))
    g = w - h * e - v * d + 2 * d * e
    b0 = b - tau * v * e + d * h**2
    j0 = j - w * d + d * h * v
    num = e * b0 + d * j0 - d * h * w - k
    # g * H_o contains no divisions.
    U = plus(
        (g, H), (1, {4: num, 2: b0 * g + (h - d) * num, 1: j0 * g + (v - e) * num})
    )
    error = plus((1, product(U, L, tau, rho)), (-g, T), (-d * h * g - num, H))
    assert not any(sp.expand(x) for n, x in error.items() if n not in (0, 1, 2, 4))
    print("Products three and four modulo E verified with arbitrary tau, rho.")
    a, z = sp.symbols("a z")
    for n, r, s in [(32, 3, 2), (44, 4, 3)]:
        D = -h * r / s
        E = (a - r * v) / s
        W = h * (v - E) + z / r
        sub = {d: D, e: E, w: W}
        w0, T7 = sp.expand(W), sp.expand(W + h * E + v * D)
        if n == 32:
            assert sp.expand(w0 - h * (5 * v - a) / 2 - z / 3) == 0
            assert sp.expand(T7 + h * v / 2 - z / 3) == 0
            assert sp.expand(g.subs(sub) - h * (10 * v - 5 * a / 2) - z / 3) == 0
        else:
            assert sp.expand(w0 - h * (7 * v - a) / 3 - z / 4) == 0
            assert sp.expand(T7 + h * v / 3 - z / 4) == 0
            assert sp.expand(36 * g.subs(sub) - 4 * h * (77 * v - 14 * a) - 9 * z) == 0
        # H^r L^s gives the first six slots, except for a free drop four.
        Q, degree = {0: 1}, 0
        for p in [H] * r + [L] * s:
            degree += max(p)
            Q = product(Q, p, tau, rho, cut=degree - 5)
        for idx, x in zip((0, 1, 2, 3, 5), (1, 0, 0, a, z)):
            p = sp.sympify(Q.get(n - idx, 0))
            assert not sp.expand(p.subs(sub) - x)
        print("Upper five identities and fourth gate sign verified", n)
    m, n, r0, k0, z = sp.symbols("M N R K z")
    A = m**2 - n**2 + z**2 * (r0**2 - k0**2)
    B = m * r0 - n * k0
    for eps in (1, -1):
        prod = (m + n + eps * z * (r0 + k0)) * (m - n + eps * z * (r0 - k0))
        assert not sp.expand(prod - A - 2 * eps * z * B)
    print("Two real products at positive kappa verified.")


def replay(n, x, a, c, q, d):
    h, v = x[0], x[4]
    s = 2 if n == 32 else 3
    r = s + 1
    H = {8: 1, 6: h, 5: v, 3: h * ((2 * r - 1) * v - a) / s + c / r}
    T = {
        12: 1,
        10: -h / s,
        9: (a - v) / s,
        7: -h * v / s + c / r,
        6: x[1],
        5: x[2],
        3: x[3],
    }
    B = [H, {4: 1}, {2: 1}, {1: 1}, {0: 1}]
    E = B[1:]

    def lin(i, basis):
        return plus(*[(x[i + j], p) for j, p in enumerate(basis)])

    if n == 32:
        M = plus((1, T), (1, lin(6, B)))
        D = plus((1, H), (1, lin(11, E)))
        N = lin(15, B)
        V = lin(20, E)
        diff = plus((1, product(M, M)), (-1, product(N, N)))
        Y = plus((1, product(D, diff)), (1, product(V, M)), (1, product(V, N)))
        result = plus((1, Y), (-Y[8], D))
        skip = (4, 8, 27)
    else:
        M = plus((1, T), (1, lin(6, B[:-1])))
        R = plus((1, H), (1, lin(10, E[:-1])))
        N = lin(13, B[:-1])
        K = lin(17, B[:-1])
        xf = plus(
            (1, product(M, M)),
            (-1, product(N, N)),
            (x[21], product(R, R)),
            (-x[21], product(K, K)),
        )
        xg = plus((1, product(M, R)), (-1, product(N, K)))
        Y = product(
            plus((1, xf), (x[22], xg), (1, lin(23, [T, *B]))),
            plus((1, xg), (1, lin(29, [T, *B]))),
        )
        result = plus((1, Y), (-Y[12], T), (-Y[8], H))
        skip = (4, 8, 12, 39)
    assert result[n] == 1 and not result.get(n - 1) and not result.get(n - 2)
    assert result[n - 3] == a and result[n - 5] == c
    return [
        result[i] - (q if i == n - 3 - 2 * d else 0)
        for i in range(3, n - 3)
        if i not in skip
    ]


def check_derivatives():
    old = (odd_ball.HALF, odd_ball.THIRD, odd_ball.QUARTER)
    odd_ball.HALF, odd_ball.THIRD, odd_ball.QUARTER = [fmpq(1, k) for k in (2, 3, 4)]
    try:
        for n, size in ((32, 23), (44, 34)):
            x = {
                j + (j >= 5): fmpq((j**2 + 5 * j + 2) % 17 - 6, 7) for j in range(size)
            }
            abc = [fmpq(-3, 5), fmpq(2, 7), fmpq(11, 13)]
            d = 5
            Y, J, _ = odd_ball.jac(n, x, abc, d, fmpq)
            assert Y == replay(n, x, *abc, d)
            for col, i in enumerate(x):
                derivative = [fmpq(0)] * size
                for k in range(1, 16):
                    U = replay(n, {**x, i: x[i] + k}, *abc, d)
                    w = fmpq((-1) ** (k - 1) * comb(15, k), k)
                    for t in range(size):
                        derivative[t] += w * (U[t] - Y[t])
                assert derivative == J[col::size]
            print(
                "Projected direct program and all forward derivative columns verified",
                n,
                size,
            )
    finally:
        odd_ball.HALF, odd_ball.THIRD, odd_ball.QUARTER = old


def ordinary():
    from flint import fmpq_poly

    X = fmpq_poly([0, 1])
    for n in (32, 44):
        N = n // 2
        for index, (scale, amp, c0, a0, xi0) in enumerate(
            [(1, -3, 0, 0, 1), (-2, 5, 2, 1, -2), (3, 2, -5, -1, 0), (4, -1, 7, 1, 3)]
        ):
            scale, amp, c0, a0, xi0 = map(fmpq, (scale, amp, c0, a0, xi0))
            U = amp * X
            Z = scale * (X * X + c0)
            Z2 = Z * Z
            tau = amp**2 / scale
            h, v, b, j, k = map(fmpq, (1, -2, 3, -4, 5))
            s = 2 if n == 32 else 3
            d = -(s + 1) * h / s
            e = (a0 - (s + 1) * v) / s
            w = h * (v - e) + xi0 / (s + 1)
            g = w - h * e - v * d + 2 * d * e
            assert g
            alpha, delta = (h + 1) / 2, (h - 1) / 2
            H = (Z2 + alpha * Z + (alpha * v - w) * U) * (
                Z2 + delta * Z + (w - delta * v) * U
            )
            H -= alpha * delta * Z2 + (alpha * v - w) * (w - delta * v) * (
                tau * Z - c0 * amp**2
            )
            assert H == Z**4 + h * Z**3 + v * U * Z2 + w * U * Z
            b0 = b - tau * v * e + d * h * h
            j0 = j - w * d + d * h * v
            t = (e * b0 + d * j0 - d * h * w - k) / g
            T0 = (H + t * Z2 + (b0 + (h - d) * t) * Z + (j0 + (v - e) * t) * U) * (
                Z2 + d * Z + e * U
            ) - (d * h + t) * H
            T = (
                Z**6
                + (h + d) * Z**5
                + (v + e) * U * Z**4
                + (w + h * e + v * d) * U * Z**3
                + b * Z**3
                + j * U * Z2
                + k * U * Z
            )
            assert all(
                not c or j in (0, 1, 2, 4) for j, c in enumerate((T - T0).coeffs())
            )
            M = T + 2 * H + Z2 - Z + 4 * U
            R = H + 3 * Z2 - 7 * Z + U + 1
            P = -2 * H + Z2 + Z - 2 * U
            V = 3 * Z2 + U - 5
            if n == 32:
                y5 = R * (M - P)
                ans = (y5 + V) * (M + P) + 2 * R
                assert ans == R * (M * M - P * P + 2) + V * (M + P)
            else:
                R = R - 1
                K = H - Z2 + U
                rt = fmpq(7, 3)
                y5 = (M + P + rt * (R + K)) * (M - P + rt * (R - K))
                y6 = (M + P - rt * (R + K)) * (M - P - rt * (R - K))
                A = (y5 + y6) / 2
                B = (y5 - y6) / (4 * rt)
                assert A == M**2 - P**2 + rt**2 * (R**2 - K**2)
                assert B == M * R - P * K
                ans = (A - 11 * B + V + T) * (B + 2 * V - 3 * T) + T - H
            Y = ans / (scale**N)
            assert Y.degree() == n and Y[n] == 1 and not Y[n - 1]
            assert Y[n - 2] == N * c0
            assert Y[n - 3] == a0 * amp / scale**2
            assert Y[n - 5] - (N - 2) * c0 * Y[n - 3] == xi0 * amp / scale**3
        print(
            "Four ordinary-variable examples including both scaling signs and zero upper entries verified",
            n,
        )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    gate()
    check_derivatives()
    ordinary()
