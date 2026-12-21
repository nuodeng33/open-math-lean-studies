"""Independent 55-coordinate check for the polarized eight-product chart.

Only dependency: python-flint. No optimizer, numerical linear algebra,
external array, or source graph is used. The proposed center is embedded below as
integers scaled by 2**63.
"""

from math import comb

from flint import arb, arb_mat, arb_poly, ctx, fmpq, fmpq_mat, fmpq_poly

if not __debug__:
    raise RuntimeError("enable assertions")
ctx.prec = 260
n = 55
X = arb_poly([0, 1])
O = arb_poly([1])
CENTER = [
    -8464782836201250816,
    5427881054061257728,
    -2896831092024974336,
    -350874191307719552,
    -2730833287279916544,
    393937632974943616,
    -590745208946409728,
    2515053207302409728,
    11964241820034730,
    -1144720660761865216,
    64093078610008064,
    3862441456033298944,
    4477851321522410496,
    2511383943987432960,
    5995701590384031744,
    -1711244588264416768,
    805911743031866496,
    -1924610877465565696,
    -473225921016750080,
    -2654237223150071296,
    2200124202919340544,
    -2403703212824594432,
    1796301998558920192,
    1194853466978779136,
    -4890821223162067968,
    3393080795015564800,
    -1127355355132700288,
    1446418192545317888,
    1213669206541194496,
    -1211918899003486976,
    1473054025727046656,
    -624249630367778432,
    -649619568465984640,
    -18429390936415885312,
    -50626366920396184,
    -47445673082126160,
    -222523494148657152,
    -61703901147938496,
    -55114302629289904,
    -187343347510608992,
    4528783018830583808,
    2050473059422834176,
    1290256412869017344,
    564619362790188544,
    94536090220071376,
    77174591375927568,
    445972977324197248,
    -896137251615728000,
    44471372302299168,
    79588551761232976,
    -4503637579786519,
    -12313866363499892,
    1265850471135127,
    0,
    0,
]
assert len(CENTER) == n


def pol(z):
    t, a, h9, h8, h7, h6, h3 = z[:7]
    v = {"1": O, "X": X, "S": X**2, "Q": X**4 + X**3 * t, "R": X**5 + X**3 * a}
    v["H"] = X**10 + X**9 * h9 + X**8 * h8 + X**7 * h7 + X**6 * h6 + X**3 * h3
    disc = 4 * t * h9 + 8 * a + h9 * h9 - 4 * h8
    W = "RQSX"
    V = "H" + W
    W2 = "T" + V
    W3 = "D" + W2

    # The shape variables are independent. No reduced equations are used.
    def form(tags, start):
        return sum((v[k] * z[start + i] for i, k in enumerate(tags)), arb_poly())

    I = v["H"] + form(W, 7)
    J = v["R"] + form("QSX", 11)
    v["T"] = I * J
    A = v["T"] + form(V, 14)
    F = form(V, 19)
    G = form(V, 24)
    L = v["H"] + form(W, 29)
    v["B"] = A * A - F * F + L * L - G * G
    v["D"] = A * L - F * G
    P = v["B"] + form(W3, 33)
    Q = v["D"] + form(W2, 40)
    read = "B" + W3 + "1"
    Y = P * Q + form(read, 46)
    assert (
        I.degree(),
        J.degree(),
        A.degree(),
        L.degree(),
        v["B"].degree(),
        v["D"].degree(),
        Y.degree(),
    ) == (10, 5, 15, 10, 30, 25, 55)
    assert Y[55] == 1
    cols = [None] * n
    adj = {k: arb_poly() for k in v}

    def pull(tags, start, H):
        for i, k in enumerate(tags):
            assert cols[start + i] is None
            cols[start + i] = H * v[k]
            adj[k] += H * z[start + i]

    pull(read, 46, O)
    pull(W2, 40, P)
    pull(W3, 33, Q)
    B, D = adj["B"] + Q, adj["D"] + P
    A1 = 2 * B * A + D * L
    F1 = -2 * B * F - D * G
    G1 = -2 * B * G - D * F
    L1 = 2 * B * L + D * A
    pull(W, 29, L1)
    pull(V, 24, G1)
    pull(V, 19, F1)
    pull(V, 14, A1)
    T1 = adj["T"] + A1
    pull("QSX", 11, T1 * I)
    pull(W, 7, T1 * J)
    adj["H"] += L1 + T1 * J
    adj["R"] += T1 * I
    cols[:7] = [adj["Q"] * X**3, adj["R"] * X**3] + [
        adj["H"] * X**h for h in (9, 8, 7, 6, 3)
    ]
    assert max(f.degree() for f in cols) <= 54
    return (
        arb_mat([[Y[i]] for i in range(n)]),
        arb_mat([[p[i] for p in cols] for i in range(n)]),
        disc,
    )


def row_norm(A):
    # Upper bound on max row sum including the rounding of the sums.
    return max(
        sum(A[i, j].abs_upper() for j in range(A.ncols())).abs_upper()
        for i in range(A.nrows())
    )


def physical(z, verify_H=False):
    # Independent exact rational chart. Evaluate the original two
    # parallel products rather than the polarized formula in pol().
    x = fmpq_poly([0, 1])
    one = fmpq_poly([1])
    s = x * x
    t, a, h9, h8, h7, h6, h3 = z[:7]
    q = s * (s + t * x)
    r = (q + (a + t * t) * s) * x - t * q
    H = x**10 + h9 * x**9 + h8 * x**8 + h7 * x**7 + h6 * x**6 + h3 * x**3
    if verify_H:
        # Exact center check in Q[sqrt(Delta)] using pairs of fmpq.
        delta = h9 * h9 - 4 * h8 + 4 * t * h9 + 8 * a
        assert delta > 6

        def add(*args):
            return (sum(a[0] for a in args), sum(a[1] for a in args))

        def sc(t, A):
            return (t * A[0], t * A[1])

        def mul(A, B):
            return (A[0] * B[0] + delta * A[1] * B[1], A[0] * B[1] + A[1] * B[0])

        def R(v):
            return (fmpq(v), fmpq(0))

        u = (h9 / 2, fmpq(1, 2))
        v = (h9 / 2, fmpq(-1, 2))
        AA = add(R(a), sc(t, u))
        BB = add(R(a), sc(t, v))
        beta = add(R(h7), sc(-1, mul(u, BB)), sc(-1, mul(v, AA)))
        b = sc(fmpq(1, 2), add(beta, (fmpq(-1), a + t * t)))
        d = add(beta, sc(-1, b))
        cs = add(R(h6), sc(-1, mul(u, d)), sc(-1, mul(v, b)), sc(-1, mul(AA, BB)))
        val0 = add(
            mul(b, cs),
            sc(-a, add(mul(u, cs), mul(AA, d), mul(BB, b))),
            sc(-t, add(mul(AA, cs), mul(b, d))),
        )
        c = add(R(h3), sc(-1, val0))
        e = add(cs, sc(-1, c))

        def side(u, b, c):
            return (r + u[0] * q + b[0] * s + c[0] * x, u[1] * q + b[1] * s + c[1] * x)

        raw = mul(side(u, b, c), side(v, d, e))

        def reduce_old(y):
            return y - y[5] * r - y[4] * q - y[2] * s - y[1] * x

        assert reduce_old(raw[0]) == H and not reduce_old(raw[1])

    def affine(basis, offset):
        return sum((u * z[offset + j] for j, u in enumerate(basis)), fmpq_poly())

    low = [r, q, s, x]
    old = [H, r, q, s, x]
    T = (H + affine(low, 7)) * (r + affine([q, s, x], 11))
    A = T + affine(old, 14)
    F = affine(old, 19)
    G = affine(old, 24)
    L = H + affine(low, 29)
    plus = (A + L + F + G) * (A + L - F - G)
    minus = (A - L + F - G) * (A - L - F + G)
    B = (plus + minus) / 2
    D = (plus - minus) / 4
    P = B + affine([D, T, H, r, q, s, x], 33)
    Q = D + affine([T, H, r, q, s, x], 40)
    Y = P * Q + affine([B, D, T, H, r, q, s, x, one], 46)
    assert Y.degree() == 55 and Y[55] == 1
    return Y


def independent_center():
    # The chart polynomial, with the five coordinates of H free, has
    # total degree at most 14. In rational interpolation the shifted
    # points are formal parameter values and need no sign condition.
    z = [fmpq(k, 2**63) for k in CENTER]
    base = physical(z, True)
    columns = []
    for j in range(n):
        u = z.copy()
        diff = fmpq_poly()
        for step in range(1, 15):
            u[j] = z[j] + step
            coeff = fmpq((-1) ** (step + 1) * comb(14, step), step)
            diff += coeff * (physical(u) - base)
        columns.append(diff)
    return (
        fmpq_mat([[base[i]] for i in range(n)]),
        fmpq_mat([[p[i] for p in columns] for i in range(n)]),
    )


def check():
    z = [arb((k, -63)) for k in CENTER]
    assert all(v.is_exact() for v in z)
    y, J, d = pol(z)
    assert d > 6
    exact, jac = independent_center()
    assert y.contains(exact) and J.contains(jac)
    print(
        "Center H over Q[sqrt(Delta)], physical readout and 55x55 rational differences PASS"
    )
    # The midpoints, and only the midpoints, are used as fixed R.
    R = J.inv().mid()
    assert all(R[i, j].is_exact() for i in range(n) for j in range(n))
    eye = arb_mat([[int(i == j) for j in range(n)] for i in range(n)])
    radius = arb((1, -26))
    box = [w + arb(0, radius) for w in z]
    _, A, D = pol(box)
    c = row_norm(eye - R * A)
    b = row_norm(R * y)
    t = row_norm(R)
    assert D > 6 and c < arb(3) / 5 and b < arb((1, -49)) and t < 12500
    self_map = c + (b + t * arb((1, -41))) / radius
    assert self_map < 1
    print("precision", ctx.prec, "bits")
    print("discriminant lower bound", D.lower())
    print("norm R upper bound", t)
    print("norm R y upper bound", b)
    print("norm I - R J(box) upper bound", c)
    print("self-map ratio, targets within 2^-41", self_map)
    print("PASS")


if __name__ == "__main__":
    check()
