"""Exact W-center and fold certificates for W-READOUT.md."""

from sympy import Matrix, Poly, Symbol, eye, symbols, zeros

xvars = symbols("x:20")
pivots = tuple(i for i in range(20) if i not in (4, 5, 11))


def chart(head):
    q, d, f, j, p, v, k, g, n1, n2, r, s, *low = xvars
    x, y, m12, c, m10, m9, m7 = head
    a, b = x - d, y - f
    G = c - a * f - b * d
    A, B = d - a, f - b
    C = G - a * B - b * A
    u = m12 - a * d
    h6 = m10 - b * f - d * u
    h5 = m9 - a * G - f * u
    h3 = m7 - G * u - a * h5 - b * h6
    L = k + (y - 3 * b) * p + (x - 3 * a) * v
    M = dict(zip((0, 1, 2, 3, 4, 5, 6, 8), low, strict=True))
    M.update({16: 1, 14: x, 13: y, 12: m12, 11: c, 10: m10, 9: m9, 7: m7})
    N = {
        12: q,
        10: q * d,
        9: q * f,
        8: j,
        7: q * G,
        6: q * h6 + j * A + p,
        5: q * h5 + j * B + v,
        4: g,
        3: q * h3 + j * C + L,
        2: n2,
        1: n1,
    }
    D = {
        8: 2 * p * v,
        6: 2 * p * v * A + k * p,
        5: 2 * p * v * B + k * v,
        3: 2 * p * v * C + k * L,
    }

    def sq(a, i):
        return sum(y * a.get(i - m, 0) for m, y in a.items())

    return Matrix(
        [
            sq(M, i) - sq(N, i) + r * N.get(i, 0) + s * D.get(i, 0)
            for i in (3, 6, 5, *range(7, 23), 24)
        ]
    )


def part(j):
    a = j[3:, pivots]
    h = -a.inv() * j[3:, [4, 5]]
    l = j[1:3, [4, 5]] + j[1:3, pivots] * h
    return a, h, l


def disc(a):
    return a.trace() ** 2 - 4 * a.det()


head_0 = (1, 2, -1, 3, -2, -1, 1)
points = [
    (1, 0, -2, -2, 0, 0, 1, 1, 2, 0, -1, 0, 0, 1, -2, -1, 2, 1, -2, -2),
    (1, -2, 1, 1, 0, 0, 1, 0, -2, -1, -2, 0, 0, -1, 2, -1, 0, 2, 0, 2),
    (1, 0, 0, 2, 0, 0, 1, 1, 2, 1, -1, 0, -1, 2, 0, 2, -1, 2, -2, -2),
    (1, -2, 1, -2, 0, 0, 1, 0, 2, 0, -2, 0, 0, 2, 0, 1, 2, -1, 0, -1),
]


def folds(j, a, h, l, z):
    k = z[6]
    # sigma is the variable t.
    t = Symbol("t")
    # lift a right eigenvector and left eigenvector
    b = l + k * t * eye(2)
    R = b.adjugate()[:, 0]
    U = b.adjugate()[0, :]
    D = Poly(b.det(), t)
    V = zeros(20, 1)
    V[4], V[5] = R
    w = h * R
    for i, m in enumerate(pivots):
        V[m] = w[i]
    line = dict(zip(xvars, z, strict=True))
    line[xvars[11]] = t
    J = j.xreplace(line)
    V[11] = -(J[0, :] * V)[0] / (k * k)
    N = Matrix.hstack(Matrix([[0]]), U, -U * J[1:3, pivots] * a.inv())
    for expr in (*tuple(J * V), *tuple(N * J)):
        assert Poly(expr, t).rem(D).is_zero
    # Hessian contraction
    out = 0
    for i in range(1, 20):
        if N[i] != 0:
            cur = j[i, :].jacobian(xvars).xreplace(line)
            out += N[i] * (V.T * cur * V)[0]
    val = Poly(out, t).rem(D)
    assert D.gcd(val).degree() == 0
    assert D.discriminant() != 0 and l[0, 1] * l[1, 0] != 0
    print("fold gcd", D.gcd(val))


def main():
    f = chart(head_0)
    j = f.jacobian(xvars)
    for i, z in enumerate(points):
        J = j.xreplace(dict(zip(xvars, z, strict=True)))
        a, h, l = part(J)
        assert a.det() != 0 and disc(l) != 0
        assert (a.det() > 0) == (i >= 2) and (disc(l) > 0) == (i % 2 == 1)
        print("center", i + 1, "D", a.det(), "disc", disc(l))
        if i == 1:
            folds(j, a, h, l, z)
            nu = Matrix.hstack(zeros(2, 1), eye(2), -J[1:3, pivots] * a.inv())
            assert nu * J[:, pivots] == zeros(2, 17)
            W = (*range(7), 8)
            for idx, row in enumerate((6, 5)):
                mu = dict(zip((3, 6, 5, *range(7, 23), 24), nu[idx, :], strict=True))
                gram = Matrix([[mu.get(i + r, 0) for i in W] for r in W])
                assert gram.det() != 0
                print("invertible Gram at row", row)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    main()
