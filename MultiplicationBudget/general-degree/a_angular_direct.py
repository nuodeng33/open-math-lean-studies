"""Symbolic cross-check of the angular tape from the unshifted, full J14 chart."""

from flint import fmpq, fmpq_mpoly_ctx

import a_angular_full as cert

if not __debug__:
    raise RuntimeError("assertions required")

ring = fmpq_mpoly_ctx.get(("h", "B", "d", "j", "x", "f", "g", "y", "a", "w", "s", "k"))
inputs = ring.gens()
h, B, d, j, x, f, g, y, a, w, s, k = inputs
half = fmpq(1, 2)
zero = ring.constant(0)
one = ring.constant(1)


# Work in the original X coordinate. Keep the even constant and odd
# first variation, so products of two odd powers contribute nothing.
def mul(F, G, i):
    return sum(
        (
            u * G[i - r]
            for r, u in F.items()
            if i - r in G and not (r % 2 and (i - r) % 2)
        ),
        zero,
    )


def add(F, G, c):
    for i, v in G.items():
        F[i] = F.get(i, zero) + c * v


def get(v, tape):
    if isinstance(v, int):
        return tape[v]
    # The only literals in the compiled tape are dyadic.
    return fmpq(*v.as_integer_ratio())


def main():
    H = {8: one, 6: h, 5: B, 3: g - h * (f - B) - B * (d - h)}
    T = {12: one, 10: d, 9: f, 7: g, 6: x - j * h, 5: y - j * B, 3: -j * H[3]}
    A = T.copy()
    add(A, H, w)
    L = {4: one, 2: a, 1: half - f}
    M = {i: mul(A, L, i) for i in range(17)}
    N = T.copy()
    add(N, H, j)
    N[4] = k
    r12 = zero

    def row(i):
        return (
            mul(M, M, i)
            - mul(N, N, i)
            + r12 * T.get(i, zero)
            + (s + j * r12) * H.get(i, zero)
        )

    # Eliminate from the original readout, without completing the square.
    add(M, T, -half * row(28))
    missing = {}
    for i in (26, 24, 22, 20, 18, 16):
        b = -half * row(i)
        if i == 26:
            missing[10] = b
        M[i - 16] += b
    N[2] = half * row(14)
    r12 = -row(12)
    for i in (25, 23, 21, 19, 17):
        b = -half * row(i)
        if i in (25, 23):
            missing[i - 16] = b
        M[i - 16] += b
    u = half * row(15)
    T[3] += u
    N[3] = u
    # Keep the already fitted M[7] by changing its correction.
    # Changing T[3] also changes M[5] and M[3], both free.
    missing[7] -= u
    N[1] = half * row(13)
    tape = list(inputs)
    for op, l, r in cert.ops:
        a0, b0 = get(l, tape), get(r, tape)
        tape.append(a0 + b0 if op == 1 else a0 * b0)
    y0 = [tape[i] for i in cert.eq]
    assert [missing[i] for i in (10, 9, 7)] == [y0[i] for i in (0, 4, 5)]
    want = {
        32: one,
        30: tape[cert.iu],
        29: one,
        27: tape[cert.iv],
        10: y0[1],
        8: y0[2],
        6: y0[3],
    }
    want.update({11 - 2 * i: 2 * y0[i + 6] for i in range(5)})
    for i in (3, *range(5, 33)):
        assert row(i) == want.get(i, zero), i
    print("Exact over Q in 12 independent variables, full J14 mean and difference.")
    print("Tape residual monomial counts:", [len(p) for p in y0])
    print(
        "PASS: three missing mean entries, all active outputs, leading and centering rows."
    )


if __name__ == "__main__":
    main()
