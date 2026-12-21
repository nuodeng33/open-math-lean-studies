"""Curvature at the three generic degree-44 walls. Packed jets, python-flint."""

from flint import nmod_mat, nmod_poly

if not __debug__:
    raise RuntimeError("enable assertions")

P = 1009
X = nmod_poly([0, 1], P)
UNIT = X**0
ZERO = X * 0
STEP = 48
EPS = X**STEP
N = 43


def matrix(rows):
    return nmod_mat(rows, P)


def comb(a, v):
    return sum((c * h for c, h in zip(a, v, strict=True)), ZERO)


def app(z, escape):
    L = X**4 + X**2 * z[0] + X * z[1]
    H = X**8 + comb(z[2:8], [X**j for j in [6, 5, 4, 3, 2, 1]])
    T = H * L
    D = [H, X**4, X**2, X]
    W = [T, *D, UNIT]
    M = T + comb(z[8:12], D)
    R = H + comb(z[12:15], D[1:])
    A = comb(z[15:19], D)
    if escape:
        K = comb(z[19:22], D[:3])
        h = 2 * z[22]
        T1 = M**2 - 2 * X * K - z[23] * K**2
        T2 = (M + z[22] * R + A) * (M + z[22] * R - A)
        F = T1 + z[24] * (T2 - T1)
        b = pow(int(h[0]), -1, P)
        error = 1 - b * h
        G = (T2 - T1) * b * (1 + error + error**2)
    else:
        K = comb(z[19:23], D)
        G = M * R - A * K
        F = (M + A) * (M - A) + z[23] * (R + K) * (R - K) + z[24] * G
    F += comb(z[25:31], W)
    G += comb(z[31:37], W)
    return F * G + comb(z[37:43], W), W


def sample(kind):
    state = 1
    z = []
    for _ in range(N):
        state = state * 48271 % 2147483647
        z.append(UNIT * (state % P))
    if kind:
        z[23] = ZERO
    else:
        z[38] += 222
    value, old = app(z, kind == 2)
    assert value.degree() == 44 and value[44] == 1 and value[43] == 0

    def shift(i, j=None):
        p = z[:]
        p[i] = p[i] + EPS
        if j is not None:
            p[j] = p[j] + EPS
        return app(p, kind == 2)[0]

    all_one = [shift(i) for i in range(N)]
    J = matrix([[int(f[i + STEP]) for f in all_one] for i in range(N)])
    if kind:
        k = J.inv().tolist()[23]
        assert int(J.det()) == [0, 435, 869][kind]
    else:
        K, dim = J.transpose().nullspace()
        assert dim == 1
        k = [K[i, 0] for i in range(N)]
        k = [int(t) * pow(int(k[-1]), -1, P) % P for t in k]
    assert int(k[3]) == [385, 806, 655][kind]

    def apply(f, step=0):
        return (
            sum(int(k[i]) * int(f[j]) for i, j in enumerate(range(step, N + step))) % P
        )

    def second(f):
        return apply(f, STEP * 2)

    use = [i for i in range(39) if not (kind and i == 23)]
    Q = [second(a) for a in all_one]

    def entry(i, j):
        if i == j:
            return 2 * Q[i] % P
        return (second(shift(i, j)) - Q[i] - Q[j]) % P

    h = matrix([[entry(i, j) for i in use] for j in use])
    beta = matrix([[apply(u * v) for u in old[:-1]] for v in old[:-1]])
    print(
        ["horizontal", "collision", "X escape"][kind],
        "normal at 3",
        k[3],
        "order",
        len(use),
        "Hessian",
        h.det(),
        "product form",
        beta.det(),
    )
    assert h.det() and beta.det()
    if not kind:
        R, dim = J.nullspace()
        assert dim == 1
        n = matrix([[int(R[i, 0])] for i in use])
        assert (n.transpose() * h * n)[0, 0] and (h * n)[38, 0]


if __name__ == "__main__":
    for j in range(3):
        sample(j)
    print("PASS")
