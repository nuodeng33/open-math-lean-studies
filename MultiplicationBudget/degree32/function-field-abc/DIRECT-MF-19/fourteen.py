"""The seven rows of the normalized A chart, with all target variables free."""

from flint import fmpq_mpoly_ctx

if not __debug__:
    raise RuntimeError("Use Python with assertions.")
ctx = fmpq_mpoly_ctx.get(
    (
        "K",
        "U",
        "W",
        "L",
        "G",
        "b",
        "a",
        *[f"S{i}" for i in range(15)],
        *[f"B{i}" for i in range(3, 16)],
        "t",
        "u",
        "v",
        "A",
        "D",
        "c",
        "r3",
        "eps",
        "dd",
        "pp",
        "jj",
    )
)
V = ctx.gens()
K, U, W, L, G, b, a = V[:7]
t, u, v, A, D, c, r3, eps, dd, pp, jj = V[35:]
one = ctx.constant(1)
zero = ctx.constant(0)
S = [*V[7:22], zero, one]
B = [zero] * 3 + list(V[22:35])
r = B[15]


def product(x, y):
    out = [zero] * (len(x) + len(y) - 1)
    for i, v0 in enumerate(x):
        for j, w0 in enumerate(y):
            if v0 and w0:
                out[i + j] += v0 * w0
    return out


def divide(x, y):
    assert y[-1] == one
    out = x[:]
    top = len(y) - 1
    for i in reversed(range(top, len(x))):
        for j, f in enumerate(y[:-1]):
            if f:
                out[i - top + j] -= out[i] * f
    return out[top:], out[:top]


def change(poly, mapping):
    args = list(V)
    for i, x in mapping.items():
        args[i] = x
    return poly.compose(*args)


def equations():
    e = [zero, b, a, zero, one]
    e2 = product(e, e)
    Z, rem = divide(S, e2)
    T = divide(S, product(e2, e))[1][-1]
    D0 = divide(S, e)[0]
    for i in (0, 1, 2, 4):
        Z[i] = D0[i] = zero
    p = S[14] - 4 * a
    q = S[13] - 4 * b
    ell = T * L - rem[-1] / 2 - r / 2
    h = ell + b * U + a * W
    k = ell - q * U - p * W
    F = D0[:]
    for i, z0 in enumerate(Z):
        F[i] -= L * z0
    F[6] += U
    F[5] += W
    F[3] += h
    top, left = divide(product(F, F), S)
    P = F[:]
    P[4] += G
    P[2] += a * G + K * p / 8 - (left[14] + B[14]) / 2
    P[1] += b * G + K * q / 8 - (left[13] + B[13]) / 2
    m = [z / 2 for z in top]
    m[0] += G - K / 8
    C = product(P, P)
    for i, z0 in enumerate(B):
        C[i] += z0
    for i, z0 in enumerate(product(S, m)):
        C[i] -= 2 * z0
    for i, z0 in enumerate(product(m, m)):
        C[i] -= K * z0
    assert not any(C[13:])

    def proj(i):
        return C[i] - D0[i] * C[12]

    def low(i):
        return proj(i) - Z[i] * proj(8)

    rows = [
        C[11],
        proj(10),
        proj(9),
        proj(7) - 2 * b * proj(10) - 2 * a * proj(9),
        2 * W * low(6) - (proj(8) + L * C[12]) * k - 2 * U * W * C[12],
        2 * (U * low(5) - W * low(6)),
        2 * (U * low(3) - h * low(6)),
        2 * (W * low(3) - h * low(5)),
    ]
    return rows, k


def jet(poly, d):
    return ctx.from_dict(
        {(*m[:35], 0, *m[36:]): e for m, e in poly.to_dict().items() if m[35] == d}
    )


def pole(z, h):
    assert z.degrees()[4] <= h
    return ctx.from_dict(
        {(*m[:4], h - m[4], *m[5:]): e for m, e in z.to_dict().items()}
    )


def scaled():
    rows, k = equations()
    shifts = {
        0: t**17 * c,
        1: t**3 * U,
        2: t * W,
        3: t * u,
        4: t * v,
        5: one,
        6: t * t * A,
        34: 4 + t**3 * r3,
    }
    for i in range(15):
        shifts[7 + i] = t ** (16 - i) * S[i]
    for i in range(3, 15):
        shifts[19 + i] = t ** (15 - i) * shifts[34] * (B[i] if i != 14 else t**3 * D)
    equations0 = [
        change(pole(z, h), shifts)
        for z, h in zip(rows, (0, 1, 1, 1, 2, 2, 2, 2), strict=True)
    ]
    return equations0, change(k, shifts)


def check():
    rows, k = scaled()
    weights = (4, 3, 1, 3, 3, 3, 5, 3)
    for row, w in zip(rows, weights, strict=True):
        assert min(m[35] for m in row.monoms()) == w
    # Each external variable can grow simultaneously by the indicated
    # power of theta^(-1), with theta=t^3. c represents tau/r.
    rates = {7 + i: n for i, n in enumerate((6, 5, 4, 3, 4, 3, 2, 2, 2, 1, 1, 1))}
    rates.update(
        {
            19 + i: n
            for i, n in zip(
                (3, 5, 6, 7, 8, 9, 10, 12), (4, 4, 3, 2, 3, 2, 1, 1), strict=True
            )
        }
    )
    rates[40] = 5
    for poly, w in zip([*rows, k], (*weights, 3), strict=True):
        for mon in poly.monoms():
            order = int(mon[35]) - w
            assert order % 3 == 0
            assert order // 3 >= sum(int(mon[i]) * n for i, n in rates.items())
    print("Joint growth bounds and polynomial dependence on t^3 verified.")
    j = [jet(z, w) for z, w in zip(rows, weights, strict=True)]
    P = S[14]
    Q = B[13]
    J = S[13]
    RH = (
        -3 * J
        - 6 * P * u
        + 17 * P * v
        - 12 * Q * v
        + 28 * u**2 * v
        - 6 * u * v**2
        + 24 * u * A
        - 24 * v * A
    )
    UH = 3 * u**2 * v - v**3 / 8 - 5 * v * A / 2 + 5 * v * P / 2 - 2 * v * Q
    assert j[2] == 2 * W + v
    assert change(j[1], {2: -v / 2}) == 2 * (U - UH)
    assert change(j[3], {2: -v / 2}) == RH - r3
    ans = {1: UH, 2: -v / 2, 41: RH}
    eqs = [
        2 * u**2 - 15 * u * v + 9 * v**2 / 2 - 4 * A - P + 2 * Q,
        24 * u**2 + 12 * u * v - 5 * v**2 - 16 * A + 19 * P - 16 * Q,
        88 * u**2 - 28 * u * v - v**2 - 68 * A + 46 * P - 32 * Q,
    ]
    for i, e in zip((4, 5, 7), eqs, strict=True):
        assert change(j[i], ans) == v * e
    param = {
        21: 40 * u * u + 116 * u * v - 57 * v * v,
        32: 39 * u * u + 685 * u * v / 6 - 667 * v * v / 12,
        38: 10 * u * u + 73 * u * v / 3 - 149 * v * v / 12,
    }
    assert all(not change(e, param) for e in eqs)
    assert all(not jet(k, i) for i in range(3))
    uu = change(UH, param)
    kk = change(change(jet(k, 3), ans), param)
    assert uu == 5 * v * v * (2 * u - v) / 12 and kk == 8 * uu
    B0 = (
        -(
            11520 * u**4
            + 75264 * u**3 * v
            + 77480 * u**2 * v**2
            - 105968 * u * v**3
            + 24869 * v**4
        )
        / 24
    )
    assert change(change(j[0], ans), param) == 4 * D + 4 * B[11] - 3 * S[12] + B0
    print("Row orders:", weights, "; limiting k/t^3 =", kk)

    def det(M):
        if len(M) == 1:
            return M[0][0]
        return sum(
            (
                (-1) ** i * x * det([row[:i] + row[i + 1 :] for row in M[1:]])
                for i, x in enumerate(M[0])
            ),
            zero,
        )

    pos = 256 * u * u - 4 * u * v + 359 * v * v
    assert det([[e.derivative(i) for i in (36, 37, 38)] for e in eqs]) == 8 * pos
    assert (
        det([[param[h].derivative(i) for i in (36, 37)] for h in (21, 32)]) == pos / 3
    )
    print("Both limiting determinants and the transverse derivative verified.")
    # Leading normalized coefficients, t^2 factored from the sixth
    # and third flag slots and the second slot of the two quartics.
    hi, ai = param[21], param[38]
    d = hi - ai
    f = -one
    assert not (kk % v) and not (kk % (2 * uu))
    a6 = hi - 2 * ai - kk // v
    a5 = -2 + kk // (2 * uu)
    assert a5 == 2
    a3 = 2 * ai - hi - a6 * f - a5 * d + 2 * a6 * a5

    def guard(i, j):
        return a3 - a6 * j - a5 * i + 2 * i * j

    assert guard(d - a6, f - a5) == -10 * v * (4 * u - 5 * v) / 3
    assert guard(ai, one) == -2 * v * (4 * u - 3 * v)
    print("The two gate guards and all nonzero pivots verified.")


if __name__ == "__main__":
    check()
