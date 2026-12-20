"""Exact weighted degeneration of the actual seven equations in FOURTEEN."""

from fourteen import B, S, V, change, ctx, one, scaled, t, u, v, zero

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

# An external variable of weight n is replaced by theta**(-n) times
# its new coordinate.  For c use theta**5 tau/(4+theta*r3).
s_weights = (6, 5, 4, 3, 4, 3, 2, 2, 2, 2, 1, 1, 1, 0, 0)
b_weights = {3: 4, 5: 4, 6: 3, 7: 2, 8: 3, 9: 2, 10: 1, 11: 1, 12: 1, 13: 0}
weights = {7 + i: n for i, n in enumerate(s_weights)}
weights.update({19 + i: n for i, n in b_weights.items()})
weights.update({39: 1, 40: 5})  # D=y/theta, c as above
small = {i: zero for i in (7, 8, 11, 24, 27, 28, 31)}
powers = (4, 3, 1, 3, 3, 3, 5, 3)
order = (2, 1, 3, 4, 5, 7, 0)


def limit(row, w, extra=0):
    out = {}
    for m, a in row.to_dict().items():
        assert (m[35] - w) % 3 == 0
        exponent = (m[35] - w) // 3 + extra - sum(m[i] * n for i, n in weights.items())
        assert exponent >= 0
        if exponent == 0:
            out[(*m[:35], 0, *m[36:])] = a
    return change(ctx.from_dict(out), small)


def main():
    rows, k = scaled()
    # Subtract the two exact multiples BEFORE division. Reuse U,W for
    # the new unknowns, so that the actual U0,W0 are now v*U,v*W.
    rows[4] += rows[3] / 2
    rows[7] += (4 - t**3 * S[13]) * rows[3]
    reg = {}
    for i in order:
        p = change(rows[i], {1: v * V[1], 2: v * V[2]})
        if i in (2, 1, 4, 5, 7):
            assert not p % v
            p = p // v
        reg[i] = limit(p, powers[i], int(i == 0))
    limit(k, 3)
    print("Exact v divisions and all simultaneous weights verified.")

    assert reg[0] == 4 * B[11] + 4 * V[39] - 3 * S[12] - S[9]
    subs = {}
    for i, j, pivot in ((2, 2, 2), (1, 1, 2), (3, 41, -1)):
        row = change(reg[i], subs)
        assert row.derivative(j) == pivot
        subs[j] = V[j] - row / pivot
        assert all(not subs[j].derivative(h) for h in (1, 2, 41, 30))
    assert subs[2] == -one / 2
    assert all(not change(reg[i], subs) for i in (2, 1, 3))
    low = [change(reg[i], subs) for i in (4, 5, 7)]
    C = [[f.derivative(j) for j in (21, 32, 38)] for f in low]
    assert C == [[-1, 2, -4], [19, -16, -16], [46, -32, -68]]
    a, b, c = C
    det = sum(
        a[i] * (b[(i + 1) % 3] * c[(i + 2) % 3] - b[(i + 2) % 3] * c[(i + 1) % 3])
        for i in range(3)
    )
    assert det == 24
    print("Scalar row and pivots verified. det(P,Q,A) =", det)

    # After solving the three linear equations, only the following
    # homogeneous quadratic terms survive. Check the entire remainder.
    p = 40 * u * u + 116 * u * v + (52 * B[6] - 16 * B[3] - 57) * v * v
    q = 39 * u * u + 685 * u * v / 6 + (608 * B[6] - 184 * B[3] - 667) * v * v / 12
    a0 = 10 * u * u + 73 * u * v / 3 + (136 * B[6] - 44 * B[3] - 149) * v * v / 12
    for row in low:
        rem = change(row, {21: p, 32: q, 38: a0})
        assert all(m[36] + m[37] <= 1 for m in rem.monoms())
        assert not any(rem.degrees()[j] > 0 for j in (21, 32, 38))
    jac = p.derivative(36) * q.derivative(37) - q.derivative(36) * p.derivative(37)
    assert (
        3 * jac
        == 256 * u * u
        + (128 * B[3] - 16 * B[6] - 4) * u * v
        + (359 + 288 * B[3] - 356 * B[6]) * v * v
    )
    print(
        "Full quadratic part and its Jacobian verified. All other terms are affine in u,v."
    )


if __name__ == "__main__":
    main()
