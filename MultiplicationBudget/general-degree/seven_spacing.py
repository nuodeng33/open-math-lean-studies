"""Two ordinary boundary systems at zero spacing, over the integers."""

from math import comb, factorial

from flint import fmpz_mat, fmpz_poly

X = fmpz_poly([0, 1])
E = [X**4, X**2, X, X**0]


def example(seed):
    z = []
    for _ in range(45):
        seed = seed * 48271 % 2147483647
        z.append(seed % 7 - 3)
    return z


def output(z):
    u, v, w, h4, h2, h1, d, e = z[:8]
    H = X**8 + u * X**6 + v * X**5 + w * X**3 + h4 * X**4 + h2 * X**2 + h1 * X
    L = X**4 + d * X**2 + e * X
    T = H * L
    U = [H, *E[:3]]
    V = [T, H, *E]

    def lc(i, ls):
        return sum((v * z[i + j] for j, v in enumerate(ls)), fmpz_poly([]))

    M = T + lc(15, U)
    R = H + lc(19, E[:3])
    N = lc(22, U)
    K = lc(26, U)
    A = (M - N) * (M + N) + z[30] * (R - K) * (R + K) + H * X * z[14]
    B = M * R - N * K + H * X * z[44]
    Y = (A + z[31] * B + lc(32, V)) * (B + lc(38, V)) + lc(8, V)
    assert Y.degree() == 44 and Y[44] == 1 and not Y[43]
    return Y


def jac(z):
    r = 9
    den = factorial(r)
    co = [(-1) ** (i + 1) * comb(r, i) * (den // i) for i in range(1, r + 1)]
    co.insert(0, -sum(co))
    vals = []
    for j in range(45):
        f = fmpz_poly([])
        for k, w in enumerate(co):
            x = z[:]
            x[j] += k
            f += output(x) * w
        q, rem = divmod(f, fmpz_poly([den]))
        assert not rem and q.degree() <= 42
        vals.append([int(q[i]) for i in range(43)])
    return vals


def sign(t):
    assert t
    return 1 if t > 0 else -1


def test(seed, j):
    z = example(seed)
    z[30] = z[j] = 0
    u, v, w, _, _, _, d, e = z[:8]
    h = w - u * e - v * d + 2 * d * e
    Y = output(z)
    alpha, beta = int(Y[42]), int(Y[41])
    chi = int(Y[39]) - alpha * beta
    star = alpha * beta + 11 * chi
    assert 44 * h == 28 * (u - 2 * d) * (v - 2 * e) + star
    other = 44 if j == 14 else 14
    assert u - 2 * d > 0 and h * star < 0 and z[other] != 0
    D = jac(z)
    det = fmpz_mat([r for i, r in enumerate(D) if i not in (30, j)]).det()
    assert det % 65537
    return sign(h), sign(z[other]), int(det % 65537)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for j, last in ((14, 39), (44, 24)):
        sol = set()
        for s in (1, 8, 15, last):
            t = test(s, j)
            sol.add(t[:2])
            print("fixed index", j, "seed", s, "h,other sign,det mod 65537", t)
        assert len(sol) == 4
    print("PASS")
