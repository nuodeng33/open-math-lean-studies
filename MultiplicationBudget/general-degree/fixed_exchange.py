"""Interval proof of the fixed-output exchange-circle normal form.

Only dependency: python-flint. Run with assertions enabled.
No numerical search code is imported. All derivatives of polynomial
outputs are exact four-point interpolation identities with ball inputs.
"""

from flint import arb, arb_mat, arb_poly, ctx

# Central h=(H6,H5,H4,H3,H2,H1), M, R-H, K, b, u, v, w.
SEED = [
    0,
    0,
    1,
    0,
    0,
    1,
    0,
    0,
    "-.3983375349244635",
    ".9719220796333365",
    "1.2663968038734355",
    ".04643818004205705",
    0,
    1,
    0,
    -3,
    -8,
    0,
    1,
    -2,
    1,
    "-1.6183214270742543",
    ".1735558684260411",
    "-1.435891164723267",
    "-.7812915077989885",
    "-.19620112262047348",
    "-.33690884128021026",
    "1.6950108583166017",
    "-.870692884510527",
    "-.02312552799541242",
    "-.7793368265898784",
    "1.0046774560991973",
    ".26731158480606493",
    "-.7866102871975033",
    "1.8021923251879395",
    ".1534266850803687",
    0,
    0,
    0,
    0,
]
FREE = (11, 8, 26, 22, 9, 28)
assert len(SEED) == 40
X = [arb_poly([0] * j + [1]) for j in range(9)]


def comb(c, v):
    assert len(c) == len(v)
    return sum((a * b for a, b in zip(v, c)), arb_poly())


def evaluate(z):
    H = X[8] + comb(z[2:8], [X[i] for i in (6, 5, 4, 3, 2, 1)])
    L = X[4] + X[2] * z[0] + X[1] * z[1]
    T = H * L
    V = [T, H, X[4], X[2], X[1], X[0]]
    B = [H * H, H * X[2], H * X[1], L * X[2], L * X[1], X[3]]
    P = T + comb(z[8:12], V[1:5])
    R = H + comb(z[12:15], V[2:5])
    G = P * R - comb(z[15:21], B) * arb("0.25") + comb(z[28:34], V)
    F = P * P + G * z[21] + comb(z[22:28], V)
    Y = F * G + comb(z[34:40], V)
    assert Y[44] == 1 and Y[43] == 0
    return [Y] + [G * h for h in B]


def offset(z, j, h):
    w = z[:]
    w[j] += h
    return w


def diff(fun, z, j):
    # Per-coordinate degree <= 4. Each column of the tangent
    # matrix, too, has degree <= 4 in every free variable.
    def step(h):
        return fun(offset(z, j, h)) - fun(offset(z, j, -h))

    return (step(1) * 8 - step(2)) * (arb(1) / 12)


def data(z):
    # Columns 0:40 are J. The next three use r,y,z in the
    # six-square basis. Last two use (-r+x+z), (-r+s+2z).
    _, _p, r, s, x, y, v = evaluate(z)
    jets = [diff(lambda w: evaluate(w)[0], z, i) for i in range(40)]
    columns = jets + [r, y, v, x + v - r, s + 2 * v - r]
    return arb_mat([[col[j] for col in columns] for j in range(43)])


def split(D):
    return (
        arb_mat([[D[i, j] for j in range(43)] for i in range(43)]),
        arb_mat([[D[i, j] for j in (43, 44)] for i in range(43)]),
    )


def entries(M):
    return [M[i, j] for i in (40, 41, 42) for j in (0, 1)]


def equations(z):
    T, N = split(data(z))
    inv = T.inv()
    A = inv * N
    value = arb_mat([[v] for v in entries(A)])
    columns = []
    for k in FREE:
        t, n = split(diff(data, z, k))
        columns.append(entries(inv * (n - t * A)))
    return value, arb_mat(list(map(list, zip(*columns)))), T


def maxnorm(A):
    # Compare exact Arb endpoints, never two overlapping intervals.
    return max(
        sum(abs(A[i, j]) for j in range(A.ncols())).upper() for i in range(A.nrows())
    )


def rounded(x):
    unit = arb(2) ** 260
    return arb((x.mid() * unit).floor().unique_fmpz()) / unit


def main():
    ctx.prec = 480
    z = [arb(v) for v in SEED]
    for _ in range(4):
        f, A, _ = equations(z)
        step = A.inv() * f
        for j, k in enumerate(FREE):
            z[k] = rounded(z[k] - step[j, 0])
    f, A, _ = equations(z)
    op = arb_mat([[x.mid() for x in row] for row in A.inv().tolist()])
    radius = arb(2) ** -160
    box = z[:]
    for k in FREE:
        box[k] = arb(z[k], radius)
    _, der, T = equations(box)
    I = arb_mat([[int(i == j) for j in range(6)] for i in range(6)])
    eta = maxnorm(op * f)
    theta = maxnorm(I - op * der)
    kappa = maxnorm(T.inv())
    print("correction", eta.str(8))
    print("contraction", theta.str(8))
    print("inverse", kappa.str(8))
    assert eta < arb(2) ** -210
    assert theta < arb(2) ** -30
    assert kappa < arb(2) ** 14
    assert eta + theta * radius < radius
    print("PASS")


if __name__ == "__main__":
    main()
