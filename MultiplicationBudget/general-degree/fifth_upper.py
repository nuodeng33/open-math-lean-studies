"""A finite test of every degree-56 suffix at a fixed actual fifth product."""

from inverse_jet import (
    P,
    X,
    data,
    det,
    diff,
    interp,
    inv,
    lin,
    mul,
    newpoint,
    plus,
    rank,
    reduce_rows,
    scale,
    transpose,
)

if not __debug__:
    raise RuntimeError("enable assertions")


def setup():
    raw = newpoint(100)
    _, L, H, T, V, _, _, _ = data(raw[:43])
    h = (raw[5] - raw[2] * raw[1] - raw[3] * raw[0] + 2 * raw[0] * raw[1]) % P
    assert h
    U = [H, L, X(2), X(1)]

    def operand(i):
        return plus(T, lin(raw[i : i + 4], U))

    A = mul(operand(8), operand(12))
    B = mul(operand(16), operand(20))
    delta = (B[20] - A[20]) % P
    assert delta and raw[8] != raw[12] and raw[16] != raw[20]
    F = scale(inv(delta), diff(B, A))
    assert not any(F[21:]) and F[20] == 1 and F[19] == 0
    F = F[:21]
    # Normalize the six old coefficients of the degree-20 representative.
    for v in V:
        F = diff(F, scale(F[len(v) - 1], v))
    basis = (
        [mul(H, H)]
        + [mul(H, X(i)) for i in (6, 5, 3, 2, 1)]
        + [X(i) for i in (6, 5, 3)]
    )
    assert rank([v + [0] * (25 - len(v)) for v in V + [A, mul(T, H)] + basis]) == 17
    # Genuine sixth-product tangent has rank eight in the nine-dimensional
    # affine space of degree-20 classes. Compute before normalization:
    # remove the radial degree-20 direction and the old space instead.
    tangent = [mul(operand(i), v) for i in (16, 20) for v in U]
    assert rank([v + [0] * (25 - len(v)) for v in V + [F] + tangent]) == 15
    print("prefix h", h, "separation", delta, "genuine rank", 8)
    return H, T, V, A, F, basis, raw[24:55]


def output(w, history, index, step):
    H, T, V, A, F, basis, base = w
    U = V[:-1]
    D4 = V[2:]
    raw = ([0] * 9) + base
    if index is not None:
        raw[index] = (raw[index] + step) % P
    raw = iter(raw)

    def scalar():
        return next(raw)

    def pick(B):
        return lin([scalar() for _ in B], B)

    G = plus(F, pick(basis))
    W = V + [A, G]

    def chart(history):
        if history < 43:
            if history in (38, 41):
                B = plus(A, scale(scalar(), G))
                C = plus(A, scale(scalar(), G))
                D = plus(H, pick(D4))
            else:
                B = plus(A, scale(scalar(), G))
                C = G
                D = plus(T, pick(V[1:]))
                if history == 42:
                    B, C = C, B
            B = plus(B, pick(U))
            if history in (38, 39):
                C = plus(C, pick(U))
                correction = pick(W)
                last = pick([p for p in W if p != (H if history == 38 else T)])
                return plus(mul(D, plus(mul(B, C), correction)), last)
            unshifted = C
            C = plus(C, pick(V))
            extra = G if history == 41 else unshifted
            inner = plus(mul(D, B), scale(scalar(), extra), pick(U))
            return plus(mul(C, inner), pick(W))
        if history == 43:
            B = plus(A, scale(scalar(), G))
            D = plus(X(4), pick([X(2), X(1)]))
        else:
            B = G
            D = plus(H, pick(D4[:-1]))
        mean = plus(mul(plus(B, pick(U)), D), pick(W))
        half = pick(U + [A, G])
        return plus(mul(plus(mean, half), diff(mean, half)), pick(W))

    Y = chart(history)
    assert next(raw, None) is None
    assert len(Y) == 57 and Y[-2:] == [0, 1]
    return Y[:-2]


def minor(J, cut, columns):
    M = [[row[j] for j in columns] for row in J[cut:]]
    rows = reduce_rows(transpose(M))[1]
    assert len(rows) == len(columns)
    d = det([M[i] for i in rows])
    assert d
    return [i + cut for i in rows], d


if __name__ == "__main__":
    w = setup()
    coeff = interp(6)[1]
    for history in range(38, 45):
        J = transpose(
            [
                lin(coeff, [output(w, history, i, j) for j in range(7)])
                for i in range(40)
            ]
        )
        cut = 25 if history in (38, 39) else 18
        active = (
            (list(range(25)) + [31, 32]) if cut == 25 else (list(range(32)) + [38, 39])
        )
        assert not any(row[i] for row in J[cut:] for i in range(40) if i not in active)
        for c, cols in ((cut, active), (0, list(range(40)))):
            rows, d = minor(J, c, cols)
            print(history, "cut", c, "rank", len(cols), "det", d, "rows", rows)
    print("PASS")
