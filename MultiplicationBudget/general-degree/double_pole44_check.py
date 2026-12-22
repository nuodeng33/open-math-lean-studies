"""Independent replay of DOUBLE-POLE-44, using finite differences (python-flint).

Use exact polynomial arithmetic in F_p[X]. In a simultaneous affine input
variation, H,L have degree at most 1 and T,M,R,A,B at most 2 in the variation.
C,J have bounds 5,4 and P,Q have bounds 6,6. Thus deg(FG) <= 7+6.
Sample 0..13 on every coordinate line. No dual numbers or custom elimination.
"""

from math import comb

from flint import nmod_mat, nmod_poly

p = 1009
X = nmod_poly([0, 1], p)
SEED = [
    -7,
    -4,
    11,
    3,
    -9,
    7,
    2,
    -1,
    -2,
    -1,
    2,
    7,
    -9,
    0,
    11,
    1,
    -7,
    10,
    6,
    4,
    4,
    6,
    10,
    -7,
    1,
    11,
    0,
    -9,
    -2,
    1,
    3,
    4,
    -7,
    1,
    3,
    1,
    0,
    0,
    0,
]
ROWS = [3, *range(5, 43)]


def evaluate(v):
    d, e, *rest = v
    H = X**8 + nmod_poly([0, *reversed(rest[:6])], p)
    T = H * (X**4 + d * X**2 + e * X)
    M = T + v[8] * H + v[9] * X**4 + v[10] * X**2 + v[11] * X
    R = H + v[12] * X**4 + v[13] * X**2 + v[14] * X

    def shift(i):
        return (
            v[i] * T
            + v[i + 1] * H
            + v[i + 2] * X**4
            + v[i + 3] * X**2
            + v[i + 4] * X
            + v[i + 5]
        )

    A = v[28] * H + v[29] * X**4 + v[30] * X**2
    B = v[31] * H + v[32] * X**4 + v[33] * X**2
    k, u, w = v[-3:]
    common = A**2 + k * B**2
    # Even and odd parts of the two marked products, after the X^2 correction.
    half = M**2 + k * R**2 - 2 * X * A - u * common - 2 * k * w * A * B
    diff = M * R - X * B - u * A * B - w * pow(2, -1, p) * common
    return (
        (half + v[15] * diff + shift(16)) * (diff + shift(22)) + v[34] * T + v[35] * H
    )


def main():
    y = evaluate(SEED)
    assert y.degree() == 44 and y[44] == 1 and y[43] == 0
    assert y[41] == 0 and y[39] == 821 and 4 * SEED[3] + 3 * SEED[1] == 0
    columns = []
    for j in range(len(SEED)):
        col = 0 * X
        for t in range(1, 14):
            a = SEED.copy()
            a[j] += t
            weight = ((-1) ** (t + 1) * comb(13, t) * pow(t, -1, p)) % p
            col += weight * (evaluate(a) - y)
        columns.append(col)
    J = nmod_mat([[int(c[i]) for c in columns] for i in ROWS], p)
    # Jacobi's complementary minor identity also checks the high rows directly.
    high = nmod_mat([[int(c[i]) for c in columns[:-3]] for i in ROWS[3:]], p)
    inv = J.inv()
    minor = [[int(inv[i, j]) for j in range(3)] for i in range(36, 39)]
    md = int(nmod_mat(minor, p).det())
    assert int(J.det()) == 156 and md == 794
    assert minor == [[349, 542, 425], [630, 928, 778], [685, 127, 612]]
    assert int(high.det()) == 156 * 794 % p
    print("mod", p, "high entries", [int(y[i]) for i in (42, 41, 39)])
    print("det", J.det(), "inverse block", minor, "block det", md)
    print("fixed-high determinant", high.det(), "PASS")


if __name__ == "__main__":
    main()
