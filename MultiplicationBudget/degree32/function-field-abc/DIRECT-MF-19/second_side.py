"""Two real branches transverse to the second-order image of R14=0."""

from functools import cache

from fourteen import B, S, change, jet, one, scaled, u, v, zero


def det(matrix):
    size = len(matrix)

    @cache
    def minor(cols):
        if not cols:
            return one
        row = matrix[size - len(cols)]
        return sum(
            (
                (-1) ** i * row[j] * minor(cols[:i] + cols[i + 1 :])
                for i, j in enumerate(cols)
                if row[j]
            ),
            zero,
        )

    return minor(tuple(range(size)))


def coefficients():
    rows, _ = scaled()
    order = (2, 1, 3, 4, 5, 7, 0)
    powers = (4, 3, 1, 3, 3, 3, 5, 3)
    variables = (2, 1, 41, 36, 37, 38, 39)
    p = 40 * u**2 + 116 * u * v - 57 * v**2
    q = 39 * u**2 + 685 * u * v / 6 - 667 * v**2 / 12
    a = 10 * u**2 + 73 * u * v / 3 - 149 * v**2 / 12
    x = (
        3 * S[12] / 4
        + (
            11520 * u**4
            + 75264 * u**3 * v
            + 77480 * u**2 * v**2
            - 105968 * u * v**3
            + 24869 * v**4
        )
        / 96
    )
    r = (
        -3 * S[13]
        - 6 * p * u
        + 17 * p * v
        - 12 * q * v
        + 28 * u**2 * v
        - 6 * u * v**2
        + 24 * u * a
        - 24 * v * a
    )
    sol = {
        1: 5 * v**2 * (2 * u - v) / 12,
        2: -v / 2,
        21: p,
        32: q,
        38: a,
        41: r,
        39: zero,
        30: x,
    }
    leading = [jet(rows[i], powers[i]) for i in order]
    assert not any(change(z, sol) for z in leading)
    matrix = [[change(z.derivative(j), sol) for j in variables] for z in leading]
    den = det(matrix)
    pos = 256 * u * u - 4 * u * v + 359 * v * v
    assert den == -128 * v**3 * pos
    for row, i in zip(matrix, order, strict=True):
        nxt = jet(rows[i], powers[i] + 3)
        assert not nxt.derivative(40)  # c=tau/r varies with theta
        row[-1] = -change(nxt, sol)
    # Numerator of D'(0), in units 1/(3456 pos).
    num = det(matrix)
    assert not num % (-128 * v**3)
    g = (num // (-128 * v**3)) * 3456
    other = change(g, {36: -u, 37: -v})
    even = (g + other) / 2
    odd = (g - other) / 2
    assert even.derivative(16) == 864 * pos
    assert not change(even, {16: zero, 18: zero, 20: zero, 29: zero, 31: zero})
    assert all(
        all(not d or i in (16, 18, 19, 20, 29, 31, 36, 37) for i, d in enumerate(m))
        for m in even.monoms()
    )
    assert all(m[36] + m[37] == sum(m) == 9 for m in odd.monoms())
    witness = {36: zero, 37: one}
    assert change(odd, witness) == 1439945
    assert change(x, witness) == 3 * S[12] / 4 + 24869 * one / 96
    assert change(even, witness) == 3456 * 359 * (
        S[9] / 4
        + 124167 * S[11] / 11488
        - 3 * S[12] * S[13] / 16
        + 194862 * S[13] / 359
        - 4763 * B[10] / 2154
        - 856039 * B[12] / 8616
    )
    example = {36: -3 * one, 37: one, 19: zero}
    assert change(p, example) == -45
    assert change(q, example) == -565 * one / 12
    assert change(x, example) == -58915 * one / 96
    assert change(odd, example) * 369792 == 1031209387085 * 3456 * change(pos, example)
    return even, odd


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    even, odd = coefficients()
    print("Both polynomials have denominator 3456*(256*u^2-4*u*v+359*v^2).")
    print("Even numerator:", even)
    print("Odd numerator:", odd)
    print("At u=0, v=1, with all remaining labels zero, D'(0)=1439945/1240704.")
