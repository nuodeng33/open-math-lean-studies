"""Regular seven-product programs at (X^4 +/- X^(4-q))^11 for q=2,3,4.

Arb supplies only proposed dyadic matrices. Every test uses rational arithmetic.
"""

from pathlib import Path

from flint import arb_mat, ctx, fmpq, fmpq_mat, fmpq_poly

N = 36
ROWS = [i for i in range(40, 2, -1) if i not in (39, 4)]
VARS = [i for i in range(N + 1) if i != 5]
U = fmpq_poly([0, 1])
ONE = fmpq_poly([1])


def physical(x, table, guard=False):
    A, B, C = table
    Z = U**4 - A * U**2 - B * U - C
    h, b, j, k, v = x[:5]
    w = 7 * h * v / 3
    H = Z**2 + (h * U**2 + v * U) * Z + w * U**3
    T = (
        Z**3
        - (h * U**2 + v * U) * Z**2 / 3
        + (b * U**2 + j * U - h * v * U**3 / 3) * Z
        + k * U**3
    )
    if guard:
        assert x[5] == 0 and h * v != 0 and x[21] > 0
        # The third and fourth products are correct modulo a free readout.
        aa, bb = (h + 1) / 2, (h - 1) / 2
        E = (Z + aa * U**2 + (aa * v - w) * U) * (Z + bb * U**2 + (w - bb * v) * U) - H
        assert E.degree() <= 4 and E[3] == 0
        d, e = -4 * h / 3, -4 * v / 3
        bb1 = b - h * d * A - v * e + h * h * d
        jj1 = j - h * d * B - w * d + h * d * v
        g = w - h * e - v * d + 2 * d * e
        assert g == 77 * h * v / 9
        r = (w * d * A + e * bb1 + d * jj1 - h * d * w - k) / g
        E = (
            (H + r * Z + (bb1 + (h - d) * r) * U**2 + (jj1 + (v - e) * r) * U)
            * (Z + d * U**2 + e * U)
            - T
            - (r + h * d) * H
        )
        assert E.degree() <= 4 and E[3] == 0
    old = [T, H, Z, U**2, U, ONE]

    def read(a, st=0, en=6):
        return sum((x[a + i] * p for i, p in enumerate(old[st:en])), fmpq_poly())

    M = T + read(6, 1, 5)
    R = H + read(10, 2, 5)
    P = read(13, 1, 5)
    Q = read(17, 1, 5)
    # Use the actual pair of signed factors in the quadratic algebra t^2=x_21.
    a, b, c, d = M + P, R + Q, M - P, R - Q
    mean = a * c + x[21] * b * d
    cross = (a * d + b * c) / 2
    Y = (mean + x[22] * cross + read(23)) * (cross + read(29)) + x[35] * T + x[36] * H
    assert Y.degree() == 44
    out = []
    for _ in range(12):
        Y, r = divmod(Y, Z)
        out.extend(r[j] for j in range(4))
    assert not Y and out[44] == 1 and all(out[k] == 0 for k in (43, 42, 41, 39))
    return [out[i] for i in ROWS]


def derivative(x, table):
    # Every separate coordinate degree is at most four.
    cols = []
    for j in VARS:

        def run(h, j=j):
            y = x.copy()
            y[j] += h
            return physical(y, table)

        cols.append(
            [
                (a - 8 * b + 8 * c - d) / 12
                for a, b, c, d in zip(*(run(i) for i in (-2, -1, 1, 2)), strict=True)
            ]
        )
    return [v for row in zip(*cols, strict=True) for v in row]


def norm(M):
    return max(sum(abs(M[i, j]) for j in range(N)) for i in range(N))


def check(row):
    tag, *seeds = row
    q, sign = abs(tag), 1 if tag > 0 else -1
    assert q in (2, 3, 4) and len(seeds) == N + 1
    x = [fmpq(k, 2**160) for k in seeds]
    assert x[5] == 0 and max(map(abs, x)) < 2
    assert min(abs(x[0]), abs(x[4]), x[21]) > fmpq(1, 256)
    table = [-sign * fmpq(int(i == q)) for i in [2, 3, 4]]
    f = physical(x, table, True)
    J = fmpq_mat(N, N, derivative(x, table))
    # Round a proposal and certify it by a matrix product over Q.
    ctx.prec = 196
    scale = 2**96
    inv = (arb_mat(J).inv() * scale).mid()
    B = fmpq_mat(N, N, [fmpq(t.floor().unique_fmpz(), scale) for t in inv.entries()])
    D = B * J
    for i in range(N):
        D[i, i] -= 1
    b, defect = norm(B), norm(D)
    err = max(map(abs, f))
    assert b < 2**23 and defect < fmpq(1, 2**40) and err < fmpq(1, 2**150)
    r = fmpq(1, 2**104)
    if sign > 0:
        assert b < 2**16 and min(abs(x[0]), abs(x[4]), x[21]) > fmpq(1, 128)
        r = fmpq(1, 2**96)
    assert b * err < r / 2
    assert defect + b * 13 * 2**61 * r < fmpq(1, 2**15)
    print(
        "q",
        q,
        "sign",
        sign,
        "inverse bound",
        b.ceil(),
        "residual in units 2^-160",
        (err * 2**160).ceil(),
        "defect in units 2^-80",
        (defect * 2**80).ceil(),
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    path = Path(__file__).with_name("height-axes44.txt")
    data = [
        list(map(int, line.split()))
        for line in path.read_text(encoding="ascii").splitlines()
    ]
    assert [r[0] for r in data] == [2, 3, 4, -2, -4]
    for row in data:
        check(row)
    print(
        "Center |h|, |v| and x_21 exceed 1/256. Radii 2^-96 (+), 2^-104 (-), derivative norm below 2^-15."
    )
    print("PASS")
