"""Global one-position construction for history 55. Requires python-flint."""

from flint import arb, arb_mat, arb_series, ctx

if not __debug__:
    raise RuntimeError("enable assertions")

ctx.prec = 256
ctx.cap = 2

# Coordinates are k, ell, L, P=p^2. Decimal inputs are starting guesses only.
seeds = [
    (
        "-2.518225717852968",
        "1.0888458528021185",
        ".8013874239907156",
        "1.899486803738846",
    ),
    (
        "1.0916207396321507",
        "1.5964791108625467",
        ".3981283342429992",
        ".21263122051096453",
    ),
]


def rows(k, ell, L, P):
    """Three transfers at a real shape, using the two residual shape rows."""
    m = [k + ell * ell / 2 - 0.125, ell, 0.5, 0, 1]
    j0 = ell * (0.5 - k)
    v = 8 * k * k + 4 * k - 1
    beta = -ell * (v + 4 * ell * ell) / 4
    omega = k * k - k - 2 * k * ell * ell - ell * ell / 2 + 0.125
    A = -(v + 12 * ell * ell) / 4
    B = -ell * (4 * k + 1)
    C = 2 * k - 1 - 2 * ell * ell
    det = A * C - B * B
    assert 0 not in det[0] and P[0] > 0

    def solve(rhs):
        # 2m*M-2j*J+w = rhs. First cancel rows 6 through 3 at J_2=J_1=0.
        M2 = rhs[6] / 2
        M1 = rhs[5] / 2
        M0 = (rhs[4] - M2) / 2
        J0 = M1 / 2 + ell * M2 - rhs[3] / 2
        r1 = 2 * (m[0] * M1 + ell * M0 - k * J0) - rhs[1]
        r2 = 2 * (m[0] * M2 + ell * M1 + M0 / 2 - ell * J0) - rhs[2]
        J2 = (C * r1 - B * r2) / det
        J1 = (A * r2 - B * r1) / det
        M1 += J2
        M0 += ell * J2 + J1
        J0 += (0.5 - k) * J2 - ell * J1
        w = rhs[0] - 2 * (m[0] * M0 - j0 * J0)
        return [M0, M1, M2], [J0, J1, J2], w

    M, J, w = solve([-omega, 0, 0, 0, 0, 0, 4])
    c = J[2]
    gamma = w - beta * c
    assert 0 not in gamma[0]
    K = L * L - P
    d = 2 * c * L * L + 2 * (1 - J[1]) * L - M[1]
    F = 0.5 - M[0] + 2 * L * (ell - J[0]) - K

    def evaluate(rhs, is_D):
        mi, ji, wi = solve(rhs)
        s = ji[2]
        b = (wi - beta * s) / gamma
        a = s - c * b
        U = -F * b + (ell + 2 * L * k) * a - 2 * L * ji[0] - mi[0]
        V = 2 * L * L * s - 2 * P * a - d * b - 2 * L * ji[1] - mi[1]
        if is_D:
            V += (1 + c * L) * (1 + c * L) - d * d / (4 * P)
        return U, V, a, b

    carry = [0] * 7
    for i in range(3):
        for j in range(3):
            carry[1 + i + j] += J[i] * J[j] - M[i] * M[j]
    UB, VB, aB, bB = evaluate([0, 0, 0, 0, 0, 4, 0], False)
    UD, VD, aD, bD = evaluate(carry, True)
    return [UB, UD, VB, VD], [aB, aD, bB, bD]


def value_jac(x):
    cols = []
    for j in range(4):
        eqs, coeffs = rows(*(arb_series([x[i], int(i == j)]) for i in range(4)))
        cols.append([a[1] for a in eqs])
    return (
        arb_mat([[a[0]] for a in eqs]),
        arb_mat(cols).transpose(),
        [a[0] for a in coeffs],
    )


def verify(seed, index):
    x = [arb(s).mid() for s in seed]
    for _ in range(4):
        v, jac, _ = value_jac(x)
        step = (jac.inv() * v).entries()
        x = [(a - b).mid() for a, b in zip(x, step)]

    rad = arb(2) ** -88
    box = [a + arb(0, rad) for a in x]
    v, jac, _ = value_jac(x)
    inv = jac.inv()
    _, Jbox, coeffs = value_jac(box)
    I = arb_mat([[int(i == j) for j in range(4)] for i in range(4)])
    assert all(abs(a) < rad / 4 for a in (inv * v).entries())
    for row in (I - inv * Jbox).tolist():
        assert sum(abs(a) for a in row) < arb(1) / 4
    aB, aD, bB, bD = coeffs
    if index == 0:
        assert aB < 0 and 8 * aB + aD > 0
        assert bB > 0 and 8 * bB + bD < 0
    else:
        assert aB > 0 and 2 * aB + aD > 0
        assert bB > 0 and 2 * bB + bD > 0
    print("shape", index + 1, "contraction and signs verified")
    print("  k, ell, L, p^2:", *(a.str(13) for a in box))
    print("  a_B, a_D, b_B, b_D:", *(a.str(13) for a in coeffs))


if __name__ == "__main__":
    for i, seed in enumerate(seeds):
        verify(seed, i)
