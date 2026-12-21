"""Direct block/dual ball check independent of the residual 2-by-2 solve."""

from flint import arb, arb_mat, arb_series, ctx

from one_mark_55 import seeds

if not __debug__:
    raise RuntimeError("enable assertions")

ctx.prec = 300
ctx.cap = 2


def convolve(f, g):
    a = [0] * (len(f) + len(g) - 1)
    for i, x in enumerate(f):
        for j, y in enumerate(g):
            a[i + j] += x * y
    return a


def system(K, b, l, P):
    # Input order k,ell,L,p^2. Form both quartics, no beta or omega formulas.
    zero = arb_series([0, 0])
    one = arb_series([1, 0])
    f = [K + b * b / 2 - one / 8, b, one / 2, zero, one]
    g = [b * (one / 2 - K), K, b, one, zero]
    X = [a + c for a, c in zip(f, g)]
    Y = [a - c for a, c in zip(f, g)]
    z = convolve(X, Y)
    beta, omega = -z[1], -z[2]
    cols = []
    for u in [Y, X]:
        for j in range(3):
            cols.append([zero] * j + u + [zero] * (2 - j))
    cols.append([one] + [zero] * 6)
    inv = arb_mat([[a[0] for a in col] for col in cols]).transpose().inv()
    der = arb_mat([[a[1] for a in col] for col in cols]).transpose()

    def solve(rhs):
        v = inv * arb_mat([[(a + zero)[0]] for a in rhs])
        w = inv * (arb_mat([[(a + zero)[1]] for a in rhs]) - der * v)
        return [arb_series([a, c]) for a, c in zip(v.entries(), w.entries())]

    row = solve([-omega, 0, 0, 0, 0, 0, 4])
    B = solve([0, 0, 0, 0, 0, 4, 0])
    D = solve([0] + [-q for q in convolve(row[:3], row[3:6])] + [0])
    c = (row[2] - row[5]) / 2
    gamma = row[6] - beta * c
    assert 0 not in gamma[0]
    wd = 2 * c * l * l + (2 - row[1] + row[4]) * l - (row[1] + row[4]) / 2
    y2 = wd * wd / (4 * P)

    def transfer(r, carry):
        s = (r[2] - r[5]) / 2
        b0 = (r[6] - beta * s) / gamma
        a0 = s - c * b0
        d = (r[0] - r[3]) / 2 + (b - (row[0] - row[3]) / 2) * b0 - K * a0
        e = (r[0] + r[3]) / 2 + (1 - row[0] - row[3]) * b0 / 2 - b * a0
        U = (l * l - P) * b0 - 2 * l * d - e
        V = (
            2 * l * l * s
            - 2 * P * a0
            - wd * b0
            - l * (r[1] - r[4])
            - (r[1] + r[4]) / 2
            + carry
        )
        return U, V, a0, b0

    ub, vb, ab, bb = transfer(B, zero)
    ud, vd, ad, bd = transfer(D, (1 + c * l) ** 2 - y2)
    return [ub, vb, ud, vd], [ab, bb, ad, bd]


def jac(x):
    M = []
    for j in range(4):
        R, S = system(*[arb_series([a, int(j == i)]) for i, a in enumerate(x)])
        M.append([e[1] for e in R])
    return arb_mat([[e[0]] for e in R]), arb_mat(M).transpose(), [e[0] for e in S]


for n, seed in enumerate(seeds):
    x = [arb(a).mid() for a in seed]
    for _ in range(5):
        v, J, _ = jac(x)
        x = [(x0 - d).mid() for x0, d in zip(x, J.solve(v).entries())]
    rad = arb(2) ** -108
    v, J, _ = jac(x)
    Z = J.inv()
    _, O, co = jac([r + arb(0, rad) for r in x])
    assert x[3] > rad
    assert all(abs(e) < rad / 8 for e in (Z * v).entries())
    I = arb_mat([[int(i == j) for j in range(4)] for i in range(4)])
    assert all(sum(abs(a) for a in r) < arb(1) / 8 for r in (I - Z * O).tolist())
    a, b, c, d = co
    if n == 0:
        assert a < 0 and 8 * a + c > 0 and b > 0 and 8 * b + d < 0
    else:
        assert a > 0 and 2 * a + c > 0 and b > 0 and 2 * b + d > 0
    # U_B and V_B are affine in L and L^2 - p^2. Their L,p^2
    # submatrix is nonsingular, ruling out another regular limiting L.
    mt = O[0, 2] * O[1, 3] - O[0, 3] * O[1, 2]
    assert 0 not in mt
    print("Full seven-row solve", n + 1, "PASS. Linear determinant", mt.str(10))
