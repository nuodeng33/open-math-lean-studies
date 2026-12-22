import sympy as s

if not __debug__:
    raise RuntimeError("enable assertions")


def get_polys(a, b):
    u, v = s.Rational(a), s.Rational(b)
    d, e = -3 * u / 2, -3 * v / 2
    w = 5 * u * v / 2
    h = w - u * e - v * d + 2 * d * e
    p, q, r, c, t = s.symbols("p q r c t")
    D = [c, r, q, w, p, v, u, 0, 1]

    def div(P, H):
        y = P[:]
        z = [0] * (len(P) - 8)
        for i in range(len(z) - 1, -1, -1):
            z[i] = s.expand(y[i + 8])
            for j in range(8):
                y[i + j] -= H[j] * z[i]
        return z, [s.expand(a) for a in y[:8]]

    P, R = div([0] * 32 + [1], D)
    T = [0] * 13
    for i, j in enumerate(D):
        for k, l in [(1, e), (2, d), (4, 1)]:
            T[i + k] += j * l
    j = P[20] - sum(T[i] * T[20 - i] for i in range(8, 13))
    V = [T[i] + (j * D[i] if i < 9 else 0) for i in range(13)]
    A, B, C = [
        s.expand(P[n] - sum(T[i] * V[n - i] for i in range(n - 12, 13)))
        for n in (18, 17, 15)
    ]
    X6, X5, X3 = -A / 2, -B / 2, (-C + B * T[10] + A * T[9]) / 2
    g = (e * X6 + d * X5 - X3) / h
    l = X6 + (u - d) * g
    m = X5 + (v - e) * g
    H = [0, r - m, q - l, w, p - g, v, u, 0, 1]
    E = div(P, H)[1][-1]
    fs = [R[7], R[6] - t * X6, R[5] - t * X5, R[3] - t * X3, E]
    return [s.Poly(s.expand(k), p, q, r, c, t) for k in fs], [X6, X5, X3, g, l, m]


if __name__ == "__main__":
    f, _ = get_polys(-1, s.Rational(1, 2))
    nums = [
        619432055353505038496532936563,
        -584826906752786667457005466866,
        896193469618201381207631189021,
        -101910189593063396296294895938,
        360090635198867925978935554903,
    ]
    x = [s.Rational(v, 10**30) for v in nums]
    assert max(map(abs, x)) < 1
    z = dict(zip(f[0].gens, x))
    V = s.Matrix([g.eval(z) for g in f])
    J = s.Matrix([[g.diff(y).eval(z) for y in f[0].gens] for g in f])

    def norm(A):
        return max(sum(abs(v) for v in row) for row in A.tolist())

    B = J.inv()
    C = max(
        sum(
            abs(c) * sum(t) * (sum(t) - 1) * 2 ** max(0, sum(t) - 2)
            for t, c in g.terms()
        )
        for g in f
    )
    assert norm(B * V) * 10**29 < 1 and norm(B) < 7 and C < 200000
    print("correction < 1e-29, inverse norm < 7, Hessian norm < 200000")
    print("5-term weak C test passes with radius 1e-15")
