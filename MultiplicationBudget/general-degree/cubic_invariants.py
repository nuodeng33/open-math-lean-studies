"""Cubic-shift ranks in the three adjacent budgets. Requires python-flint."""

from flint import nmod_mat, nmod_poly

if not __debug__:
    raise RuntimeError("enable assertions")

p = 1009
X = nmod_poly([0, 1], p)
S, Q, I = X**2, X**4, X**0
sizes = {"A": 31, "B": 31, "C": 31, "7": 43, "39": 55}


def chart(z, kind):
    def row(i, basis):
        return sum(z[i + j] * v for j, v in enumerate(basis))

    L = Q + z[0] * S + z[1] * X
    H = X**8 + row(2, [X**j for j in (6, 5, 4, 3, 2, 1)])
    T = H * L
    E = [H, Q, S, X]
    V = [T, *E, I]
    M = T + row(8, E)
    if kind == "A":
        U = M * (Q + z[12] * S + z[13] * X)
        return (U + row(14, V)) * (U + row(20, V[:-1])) + row(25, V)
    R = H + row(12, E[1:])
    if kind == "B":
        return (M * R + row(15, V[:-1])) * (T + row(20, V[1:])) + row(25, V)
    N = row(15, E)
    if kind == "C":
        return ((M + N) * (M - N) + row(20, V[:-1])) * (R + z[19]) + row(25, V)
    K = row(19, E)
    A = (M + N) * (M - N) + z[23] * (R + K) * (R - K)
    B = M * R - N * K
    if kind == "7":
        F = A + z[24] * B + row(25, V)
        G = B + row(31, V)
        return F * G + row(37, V)
    assert kind == "39"
    basis = [X, S, Q, H, T, B, A]
    Z = (A + row(24, basis[:6])) * (B + row(30, basis[:5]))
    return (Z + row(35, basis)) * (T + row(42, basis[:4])) + row(46, [*basis, Z, I])


# The coordinate polynomials have total degree at most eleven.
inv = nmod_mat([[pow(i, j, p) for j in range(12)] for i in range(12)], p).inv()
coeff = [int(inv[1, i]) for i in range(12)]


def column(z, kind):
    n = len(z)
    y = chart(z, kind)
    assert y.degree() == n + 1 and y[n] == 0
    rows = []
    for j in range(n):
        d = coeff[0] * y
        for step in range(1, 12):
            q = z.copy()
            q[j] += step
            d += coeff[step] * chart(q, kind)
        rows.append([int(d[i]) for i in range(n)])
    jac = nmod_mat(rows, p).transpose()
    rhs = nmod_mat([[int(i == 3)] for i in range(n)], p)
    ans = jac.solve(rhs)
    return [int(ans[i, 0]) for i in range(n)]


def entries():
    seed = 1
    while True:
        seed = 48271 * seed % 2147483647
        yield seed % p


def witness(kind, cut, keep):
    stream = entries()
    base = [next(stream) for _ in range(cut)]
    rows = []
    for _ in keep:
        z = base + [next(stream) for _ in range(sizes[kind] - cut)]
        x = column(z, kind)
        rows.append([x[j] for j in keep])
    val = int(nmod_mat(rows, p).det())
    print(kind, "prefix", cut, "minor size", len(keep), "det", val)
    assert val != 0


if __name__ == "__main__":
    witness("A", 8, list(range(8)))
    for case in ("B", "C", "7", "39"):
        witness(case, 8, [0, 1, 4, 6, 7])
    for case in ("7", "39"):
        witness(case, 24, [i for i in range(24) if i not in (2, 3, 5, 12)])
