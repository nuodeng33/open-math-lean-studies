"""Wall differential of the regularized G-pole chart. Run python -B g_pole.py."""

from f_infinity import Jet, P, det

HIGH = [i for i in range(15) if i != 11]
ACT = [3, *range(5, 31)]


def prod(a, b):
    out = {}
    for i, x in a.items():
        for j, y in b.items():
            out[i + j] = out.get(i + j, 0) + x * y
    return out


def lin(*terms):
    out = {}
    for k, f in terms:
        for i, x in f.items():
            out[i] = out.get(i, 0) + k * x
    return out


def div(a, b):
    m = max(b)
    c = dict(a)
    out = {}
    for i in reversed(range(m, max(a) + 1)):
        s = c.get(i, 0)
        out[i - m] = s
        for j, y in b.items():
            if j < m:
                c[i - m + j] = c.get(i - m + j, 0) - s * y
    return out


def graph(values, col):
    assert not values[-1]
    sv = [Jet(x, slope=int(i == col)) for i, x in enumerate(values)]
    a, b, K, L, V, n2, n1, r, t, c6, c5, c3, s = sv[14:]
    S = dict(zip(HIGH, sv[:14], strict=True))
    S[16] = 1
    e = {4: 1, 2: a, 1: b}
    d = S[14] - a
    f = S[13] - b
    E = {8: 1, 6: 2 * a, 5: 2 * b, 3: 2 * a * b}

    def shapes(D):
        S[11] = D[3] + D[6] * f + D[5] * d - 2 * D[6] * D[5] + a * f + b * d
        T0 = div(S, e)
        Z = div(S, prod(e, e))
        for i in [0, 1, 2, 4]:
            T0[i] = Z[i] = 0
        mu = T0[8]
        H = lin((1, D), (-1, Z))
        T = lin((1, T0), (-mu, Z), (-mu + L + s * V, H))
        F = lin((1, T0), (-L, Z), (s * V, H))
        N = lin((1, F), (1, {2: n2, 1: n1}))
        m = div(prod(F, F), S)
        m = {i: x * pow(2, -1, P) for i, x in m.items()}
        m[0] -= K / 8
        M = lin((1, S), (K, m))
        J = lin(
            (1, M), (-1, prod(e, lin((1, T0), (-L, Z), (1, {2: n2, 1: n1})))), (-L, T)
        )
        return T, N, M, H, J

    J = shapes(E)[-1]
    D = E.copy()
    for i in (6, 5, 3):
        D[i] = E[i] - 2 * s * (J[i] - J[8] * E[i])
    T, N, M, H, J = shapes(D)
    Y = lin(
        (1, prod(M, M)),
        (-K, prod(N, N)),
        (K * r, T),
        (K * t, D),
        (-2 * K * V, prod(e, H)),
        (K, {6: c6, 5: c5, 3: c3}),
    )
    return [Y[i].slope for i in ACT]


def run():
    for k in range(3):
        params = [(j + k + 2) ** 2 + 7 for j in range(26)] + [0]
        jac = [graph(params, i) for i in range(27)]
        value = det(jac)
        assert value == [77, 109, 733][k]
        print("G determinant mod", P, value)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    run()
