"""Regular centered inverses of the two noncentered boundary axes."""

from pathlib import Path

from flint import arb, arb_mat, arb_poly, ctx

if not __debug__:
    raise RuntimeError("enable assertions")

ctx.prec = 320
X = arb_poly([0, 1])
band = 64


def chart(z, n):
    def at(start, basis):
        return sum((z[start + i] * v for i, v in enumerate(basis)), arb_poly([]))

    L = X**4 + z[0] * X**2 + z[1] * X
    H = X**8 + at(2, [X**k for k in [6, 5, 4, 3, 2, 1]])
    T = H * L
    U = [H, X**4, X**2, X]
    M = T + at(8, U)
    R = H + at(12, U[1:])
    N = at(15, U)
    K = at(19, U)
    A = (M + N) * (M - N) + z[23] * (R + K) * (R - K)
    B = M * R - N * K
    if n == 44:
        V = [T, *U, X**0]
        return (A + z[24] * B + at(25, V)) * (B + at(31, V)) + at(37, V)
    assert n == 56
    V = [*reversed(U), T, B, A]
    Z = (A + at(24, V[:6])) * (B + at(30, V[:5]))
    return (Z + at(35, V)) * (T + at(42, V[:4])) + at(46, [*V, Z, X**0])


def differential(x, n):
    z = [arb_poly([a]) for a in x]
    a = arb(3) / (2 * n)
    target = (X - a) ** (n - 1) * (X + (n - 1) * a)
    y = chart(z, n)
    assert y.degree() == n and 1 in y[n] and 0 in y[n - 1]
    cols = []
    for i in range(n - 1):
        zz = z.copy()
        zz[i] += X**band
        p = chart(zz, n)
        cols.append([p[j + band] for j in range(n - 1)])
    return arb_mat([[y[i] - target[i]] for i in range(n - 1)]), arb_mat(
        cols
    ).transpose()


def certify(n, raw):
    assert len(raw) == n - 1
    x = [(arb(v) / 10**17).mid() for v in raw]
    for _ in range(5):
        f, J = differential(x, n)
        x = [(v - d).mid() for v, d in zip(x, J.solve(f).entries(), strict=True)]
    f, J = differential(x, n)
    C = arb_mat([[v.mid() for v in row] for row in J.inv().tolist()])
    radius = arb(2) ** -68
    box = [v + arb(0, radius) for v in x]
    _, JJ = differential(box, n)
    I = arb_mat([[int(i == j) for j in range(n - 1)] for i in range(n - 1)])
    assert all(abs(v) < 80 for v in box)
    assert box[23] > arb(1) / 10
    if n == 44:
        assert 50 < 100 * box[23] < 51
    else:
        assert 10 < 100 * box[23] < 11
    assert all(sum(abs(v) for v in row) < 2**20 for row in C.tolist())
    assert all(abs(v) < arb(2) ** -150 for v in (C * f).entries())
    assert all(sum(abs(v) for v in row) < arb(1) / 8 for row in (I - C * JJ).tolist())
    print(n, "kappa", box[23].str(14))
    print("Inverse norm < 2^20; step < 2^-150; radius 2^-68; derivative error < 1/8.")


if __name__ == "__main__":
    rows = Path(__file__).with_name("boundary-axes-seeds.txt").read_text().splitlines()
    for expected, text in zip([44, 56], rows, strict=True):
        n, *values = map(int, text.split())
        assert n == expected
        certify(n, values)
