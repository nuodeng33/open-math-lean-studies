"""Exact generic two-position test on the 16 by 16 pencil of row 18."""

from inverse_jet import (
    P,
    X,
    at,
    data,
    det,
    diff,
    gcd,
    interp,
    inverse,
    lin,
    mul,
    newpoint,
    plus,
    rank,
    reduce_rows,
    scale,
    transpose,
    trim,
)


def main(seed=1):
    z = newpoint(43, seed)
    _, _L, H, T, V, *_ = data(z)
    Q, S, x = X(4), X(2), X(1)
    old = [T, H, Q, S, x]
    A = plus(T, lin(z[8:12], old[1:]))
    R = plus(Q, lin(z[12:14], [S, x]))
    F = mul(A, R)
    residual = [
        mul(*a)
        for a in (
            (T, T),
            (T, H),
            (T, S),
            (T, x),
            (H, H),
            (H, S),
            (H, x),
            (Q, S),
            (Q, x),
            (S, x),
        )
    ]
    base = [F] + V + residual

    def pad(t):
        return t + [0] * (33 - len(t))

    M = list(map(pad, base))
    _, piv = reduce_rows(M)
    assert len(piv) == 17
    assert rank(M + [pad(mul(F, b)) for b in old]) == 22
    I = inverse(transpose([[r[j] for j in piv] for r in M]))

    def project(t):
        u = at(I, [pad(t)[j] for j in piv])
        assert lin(u, M) == pad(t)
        return u[-10:]

    def square(v):
        return project(mul(v, v))

    D0, D1 = lin(z[14:19], old), lin(z[19:24], old)
    change = lin(z[24:28], old[1:])

    def matrix(l):
        W = plus(
            scale(1 - l, square(D0)),
            scale(l, square(D1)),
            scale(-l * (1 - l), square(change)),
        )
        p, q, r, s = W[:4]

        def equations(c):
            C = lin([2 * p, q, c, r + z[12] * c, s + z[13] * c], old)
            g = diff(square(C), scale(4 * p, W))
            assert not any(g[:4])
            return g[4:]

        return transpose(
            [at(interp(2), row) for row in transpose([equations(c) for c in range(3)])]
        )

    tables = [matrix(l) for l in range(5)]
    print("basis ranks", len(piv), 22)
    assert rank(tables[0]) == 2 and rank(tables[1]) == 2
    y0, y1 = square(D0), square(D1)
    assert y0[0] and y1[0] and det([y0[:2], y1[:2]]) != 0
    assert change[-1] and (2 * change[-1] + y0[0] - y1[0]) % P
    print("pencil position determinant", det([y0[:2], y1[:2]]))
    d = []
    for rows in ((0, 1, 3), (2, 4, 5)):
        f = trim(
            at(
                interp(4),
                [det([[m[j][i] for j in range(3)] for i in rows]) for m in tables],
            )
        )
        assert len(f) == 5
        d = gcd(f, d)
        print(rows, f, d)
    assert d == [0, P - 1, 1]
    print("PASS")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    main()
