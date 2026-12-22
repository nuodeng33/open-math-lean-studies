"""Two limiting real flag charts of history 57. Structural rank and curvature."""

from flint import nmod_mat, nmod_poly

if not __debug__:
    raise RuntimeError("enable assertions")
p = 1009
X = nmod_poly([0, 1], p)
one = X**0
delta = X**64


def chart(z, mode, d):
    def add(k, basis):
        return sum(z[k + j] * a for j, a in enumerate(basis))

    r, a, b, c = z[:4]
    L = X**5 - r * X**4
    if mode == 8:
        # d(1-r d)/(a d-1-z[4]d^2), through degree three in d
        e = d * (one - r * d) * (-one - a * d + (z[4] - a * a) * d**2)
    else:
        e = d
    Q = X**3 + e * X**4
    E = [L, Q, X**2, X]
    if mode == 8:
        H = X**8 + a * X**7 + b * X**6 + c * X**4 + d * X**9
        T = X**14 + add(4, [X**i for i in (12, 11, 10, 9, 7, 6, 4)])
    else:
        H = X**9 + (r - e * z[8]) * X**8 + a * X**7 + b * X**6 + c * X**4
        T = (H + add(4, E)) * (L + add(8, E[1:]))
    U = [H, *E]
    V = [T, *U, one]
    A = (T + add(11, U)) * (T + add(16, U))
    B = (T + add(21, U)) * (T + add(26, U))
    F = A + z[31] * (B - A) + add(33, V)
    G = A + z[32] * (B - A) + add(40, V)
    return F * G + z[47] * T + z[48] * H, e


def row(P, n):
    return [int(P[i + 64 * n]) for i in range(6, 55)]


if __name__ == "__main__":
    s = 1
    z = []
    for _ in range(49):
        s = s * 48271 % 2147483647
        z.append((s % p) * one)
    for mode in [8, 9]:
        rows = []
        for i in range(49):
            w = z[:]
            w[i] += delta
            P, _ = chart(w, mode, 0 * one)
            assert P[56] == 1 and P[55] == 0
            rows.append(row(P, 1))
        M = nmod_mat(rows, p).transpose()
        print(mode, "rank", M.rank(), "determinant", M.det())
        assert M.det()
        # Fixed high h lift over d. Use powers of X^64 for d.
        w = z[:]
        for n in [1, 2, 3]:
            P, _ = chart(w, mode, delta)
            b = nmod_mat([row(P, n)], p).transpose()
            a = M.solve(b)
            w = [v - int(a[j, 0]) * delta**n for j, v in enumerate(w)]
        P, e = chart(w, mode, delta)
        assert not any(any(row(P, n)) for n in [1, 2, 3])

        # Plane in the form A=eB-rD+c
        def col(i, poly=P):
            return sum(int(poly[i + 64 * n]) * delta**n for n in range(4))

        r = w[0]
        c = col(4) + r * col(5) - e * col(3)
        jet = nmod_mat([[int(v[64 * n]) for v in [e, r, c]] for n in range(1, 4)], p)
        print(jet, "determinant", jet.det())
        assert jet.det()
    print("PASS")
