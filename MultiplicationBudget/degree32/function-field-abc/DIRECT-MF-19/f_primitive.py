"""F-PRIMITIVE.md. Two full-weight restrictions and seven transition charts.
Run python -B f_primitive.py with assertions enabled.
"""

from f_infinity import OUT, Jet, P, W, det, gcd, interpolate, mul, rem, square, trim

WEIGHTS = (
    [4, 2, 3, 8, 10, 11, 13, 12, 15, 14, 16, 3]
    + [16 - i for i in W]
    + [2, 3, 4, 5, 6, 7, 9]
)
DEG = sum(32 - i for i in OUT) - sum(WEIGHTS[:20])
assert DEG == 160


def volume(src, axis=0):
    X = [Jet(x, [int(i == j) for j in range(20)]) for i, x in enumerate(src[:20])]
    q, d, f, j, p, v, k, g, n1, n2, r, s, *low = X
    x, y, m12, c, m10, m9, m7 = src[20:]
    a = x - d
    b = y - f
    G = c - a * f - b * d
    A = d - a
    B = f - b
    C = G - a * B - b * A
    u = m12 - a * d
    H6 = m10 - b * f - d * u
    H5 = m9 - a * G - f * u
    H3 = m7 - G * u - a * H5 - b * H6
    # In charts 1,...,5 the input p,v,k stand for local coordinates.
    T, R = p, k
    if axis == 1:
        k = p * R
    if axis == 2:
        p = R * p
    if axis == 3:
        k = v * R
    if axis == 4:
        v = R * v
    if axis == 5:
        p = R * p
        v = R * v
    L = k + (y - 3 * b) * p + (x - 3 * a) * v
    N = {
        12: q,
        10: q * d,
        9: q * f,
        8: j,
        7: q * G,
        6: q * H6 + j * A + p,
        5: q * H5 + j * B + v,
        4: g,
        3: q * H3 + j * C + L,
        2: n2,
        1: n1,
    }
    if axis == 0:
        h, i, eta, m = 2 * p * v, p * k, v * k, k * k
    if axis == 1:
        h, i, eta, m = 2 * v, p * R, v * R, p * R * R
    if axis == 2:
        h, i, eta, m = 2 * T * v, T * k, v, k
    if axis == 3:
        h, i, eta, m = 2 * p, p * R, v * R, v * R * R
    if axis == 4:
        h, i, eta, m = 2 * p * X[5], p, X[5] * k, k
    if axis == 5:
        h, i, eta, m = 2 * T * X[5], T, X[5], 1
    D = {
        8: h,
        6: h * A + i,
        5: h * B + eta,
        3: h * C + (y - 3 * b) * i + (x - 3 * a) * eta + m,
    }
    M = dict(zip(W, low, strict=True))
    M.update({16: 1, 14: x, 13: y, 12: m12, 11: c, 10: m10, 9: m9, 7: m7})
    J = []
    for i in OUT:
        o = square(M, i) - square(N, i) + r * N.get(i, 0) + s * D.get(i, 0)
        J.append(o.grad)
    return det(J)


def line(wall, choice, col=8):
    step = {col, 10, 11, *range(12, 19)}

    def scalar(i, j):
        return (
            0
            if i == wall + 4
            else ((j + 11) ** 5 + 17 + (i + 1) * (j + 21) ** 3 + 37 * i * i) % P
        )

    def a(i):
        return i + 50 if i not in step else i + 70 + choice * 101

    return [
        trim([scalar(i, a(i))] + [0] * (w - 1) + [scalar(i, a(i) + 37)])
        for i, w in enumerate(WEIGHTS)
    ]


def ev(f, t):
    if len(f) < 2:
        return f[0] if f else 0
    return (f[0] + f[-1] * pow(t, len(f) - 1, P)) % P


def restriction(row):
    return interpolate([volume([ev(f, t) for f in row]) for t in range(DEG + 3)], DEG)


def check_content(wall):
    row = line(wall, 0)
    other = line(wall, 1)
    assert all(row[i] == other[i] for i in [*range(8), 9, *range(19, 27)])
    left = restriction(row)
    right = restriction(other)
    assert len(left) == len(right) == DEG + 1
    h = gcd(left, right)
    expected = row[6] if wall < 2 else mul(row[0], mul(row[4], row[5]))
    assert len(h) == len(expected) == (14 if wall < 2 else 26)
    assert not rem(expected, h)
    print(
        "F",
        wall,
        "leading coefficients",
        left[-1],
        right[-1],
        "common weight",
        len(h) - 1,
    )


def check_transitions():
    for axis, zeros, want in [
        (0, (4, 5), 1000),
        (1, (4, 6), 15),
        (2, (4, 6), 456),
        (3, (5, 6), 960),
        (4, (5, 6), 117),
        (5, (4, 6), 433),
        (5, (5, 6), 328),
    ]:
        src = [0 if j in zeros else (j + 2) ** 2 + 2 for j in range(27)]
        val = volume(src, axis)
        assert val == want != 0
        print("transition", axis, "zeros", zeros, "Jacobian", val)


if __name__ == "__main__":
    for wall in range(3):
        check_content(wall)
    check_transitions()
