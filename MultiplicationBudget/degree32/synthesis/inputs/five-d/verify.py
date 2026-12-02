"""Exact arithmetic for the B 20 by 12 circuit. Python 3.8+, standard library."""

from fractions import Fraction as F
from math import comb


def trim(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    return p


def coeff(p, i):
    return p[i] if 0 <= i < len(p) else 0


def add(*ps):
    return trim(sum(coeff(p, i) for p in ps) for i in range(max(map(len, ps), default=0)))


def scale(a, p):
    return trim(a * c for c in p)


def sub(p, q):
    return add(p, scale(-1, q))


def mul(p, q):
    if not p or not q:
        return []
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return trim(out)


def xm(i):
    return [0] * i + [1]


one, x, x2, x3 = (xm(i) for i in range(4))


def lin(cs, basis):
    assert len(cs) == len(basis)
    return add(*(scale(c, b) for c, b in zip(cs, basis)))


def divide(p, q):
    """Euclidean division by a monic polynomial, with ascending coefficients."""
    assert q and q[-1] == 1
    r = trim(p)
    s = [0] * max(0, len(r) - len(q) + 1)
    while len(r) >= len(q):
        j, c = len(r) - len(q), r[-1]
        s[j] = c
        for i, v in enumerate(q):
            r[i + j] -= c * v
        r = trim(r)
    return trim(s), r


def quo(p, q):
    return divide(p, q)[0]


def rem(p, q):
    return divide(p, q)[1]


def split(p, basis):
    """Coordinates on distinct monic pivots, plus the complement remainder."""
    assert all(b and b[-1] == 1 for b in basis)
    assert len(set(map(len, basis))) == len(basis)
    r = list(p)
    cs = [0] * len(basis)
    for j in sorted(range(len(basis)), key=lambda k: len(basis[k]), reverse=True):
        cs[j] = coeff(r, len(basis[j]) - 1)
        r = sub(r, scale(cs[j], basis[j]))
    return cs, r


def coords(p, basis):
    cs, r = split(p, basis)
    assert not r, ("outside span", r)
    return cs


def circuit(theta, registers=False):
    assert len(theta) == 33
    g, a, b, c = theta[:4]
    U = add(xm(4), scale(g, x3))
    V0 = mul(add(U, scale(a + 1, x2), scale(b, x)),
             add(U, scale(a, x2), scale(c, x)))
    low = [x, x2, U]
    Q = mul(add(V0, lin(theta[4:7], low)), add(U, lin(theta[7:9], low[:2])))
    mid = low + [V0]
    G = mul(add(Q, lin(theta[9:13], mid)), add(V0, lin(theta[13:16], low)))
    high = mid + [Q]
    last = mul(add(G, lin(theta[16:21], high)), add(Q, lin(theta[21:25], mid)))
    p = lin(theta[25:33], [one] + high + [G, last])
    if not registers:
        return p
    B = add(Q, lin(theta[21:25], mid), scale(F(theta[31], theta[32]), one))
    return p, B


def jacobian(theta):
    """Integer derivatives, reconstructed by degree-eight interpolation."""
    base = circuit(theta)
    columns = []
    for j in range(33):
        derivative = []
        for t in range(1, 9):
            shifted = list(theta)
            shifted[j] += t
            weight = (-1) ** (t + 1) * comb(8, t) * (840 // t)
            derivative = add(derivative, scale(weight, sub(circuit(shifted), base)))
        assert all(a % 840 == 0 for a in derivative)
        columns.append([coeff(derivative, i) // 840 for i in range(33)])
    return [list(row) for row in zip(*columns)]


class Dual101:
    """A scalar a + b epsilon in F_101[epsilon]/epsilon^2."""
    def __init__(self, a, b=0):
        self.a, self.b = a % 101, b % 101

    def __add__(self, other):
        if not isinstance(other, Dual101):
            other = Dual101(other)
        return Dual101(self.a + other.a, self.b + other.b)

    __radd__ = __add__

    def __mul__(self, other):
        if not isinstance(other, Dual101):
            other = Dual101(other)
        return Dual101(self.a * other.a, self.a * other.b + self.b * other.a)

    __rmul__ = __mul__

    def __bool__(self):
        return bool(self.a or self.b)


def dual_jacobian(theta):
    cols = []
    for j in range(33):
        out = circuit([Dual101(v, int(i == j)) for i, v in enumerate(theta)])
        cols.append([a.b for a in out] + [0] * (33 - len(out)))
    return [list(row) for row in zip(*cols)]


def determinant(matrix):
    """Fraction-free elimination; every division is checked."""
    a = [row[:] for row in matrix]
    previous, sign = 1, 1
    for k in range(len(a) - 1):
        pivot_row = next((i for i in range(k, len(a)) if a[i][k]), None)
        if pivot_row is None:
            return 0
        if pivot_row != k:
            a[k], a[pivot_row] = a[pivot_row], a[k]
            sign *= -1
        pivot = a[k][k]
        for i in range(k + 1, len(a)):
            for j in range(k + 1, len(a)):
                num = a[i][j] * pivot - a[i][k] * a[k][j]
                a[i][j], residual = divmod(num, previous)
                assert not residual
            a[i][k] = 0
        previous = pivot
    return sign * a[-1][-1]


def expand(p, B):
    A, E = divide(p, B)
    V, J = divide(A, B)
    return V, J, E


def early_registers(g, V):
    U = add(xm(4), scale(g, x3))
    basis = [one, x, x2, U, x3, mul(x, U), mul(x2, U)]
    cs = coords(sub(V, mul(U, U)), basis)
    k, j, h = cs[4:]
    a = (h - 1) * F(1, 2)
    c = k - a * j + g * a * (a + 1)
    b = j - c
    V0 = mul(add(U, scale(a + 1, x2), scale(b, x)), add(U, scale(a, x2), scale(c, x)))
    return (g, a, b, c), U, V0


def recover_circuit(p, B, alpha, beta, gamma, delta):
    """Return the unique original 33-tuple on the stated open chart."""
    lam7 = p[-1]
    f = scale(F(1, lam7), p)
    g = coeff(f, 31) * F(1, 8)
    V, _, E = expand(f, B)
    early, U, V0 = early_registers(g, V)
    D = [one, x, x2, U]
    W = D + [V0]
    M, L = divide(B, V)
    H, r = divide(V, M)
    r3 = coeff(r, 3)
    assert len(L) <= 7 and r3
    v = coords(M, D)[1:3]
    m = add(U, lin(v, [x, x2]))
    base = sub(B, mul(V0, m))
    # The columns [x²m], [xm] have pivots 6 and 5. [Um] supplies the last pivot.
    def low3(q):
        return coeff(split(q, W + [mul(x, m), mul(x2, m)])[1], 3)
    assert low3(mul(U, m)) == -r3
    uU = low3(base) / F(-r3)
    cs = coords(sub(base, scale(uU, mul(U, m))), W + [mul(x, m), mul(x2, m)])
    u = [cs[-2], cs[-1], uU]
    Q = mul(add(V0, lin(u, D[1:])), m)
    l6, *t = coords(sub(B, Q), W)
    T = lin([alpha, beta, gamma, delta], [V, M, x2, x])
    C = add(scale(-alpha, H), [alpha * alpha - beta])
    w = coords(sub(add(B, T), Q), W)[1:]
    z = coords(sub(add(V, C), V0), D)[1:]
    G = mul(add(Q, lin(w, W[1:])), add(V0, lin(z, D[1:])))
    A = quo(f, B)
    _, *s = coords(sub(A, G), W + [Q])
    actual_product = mul(add(G, lin(s, W[1:] + [Q])), add(Q, lin(t, W[1:])))
    lambdas = coords(sub(f, actual_product), W + [Q, G])
    assert lambdas[6] == l6 and not split(E, W)[1]
    theta = list(early) + u + v + w + z + s + t + [lam7 * i for i in lambdas] + [lam7]
    assert circuit(theta, True) == (p, B)
    return theta


def high_data(p, high):
    """Six high coefficients in the order 10,9,8,6,5,4."""
    f = scale(F(1, p[-1]), p)
    g = coeff(f, 31) * F(1, 8)
    Bstar = add(xm(12), scale(3 * g, xm(11)), lin(high, [xm(i) for i in (10, 9, 8, 6, 5, 4)]))
    V = expand(f, Bstar)[0]
    l7 = coeff(rem(Bstar, V), 7)
    Bstar = sub(Bstar, scale(l7 * F(1, 3), xm(7)))
    V, Jstar, _ = expand(f, Bstar)
    M, Lstar = divide(Bstar, V)
    H, r = divide(V, M)
    assert len(Lstar) <= 7
    r3 = coeff(r, 3)
    S = [xm(i) for i in range(7)] + [V, mul(x, V), mul(x2, V)]
    basis = S + [mul(x3, V), mul(x3, H)]
    j, k = coords(Jstar, basis)[-2:]
    rho, eta = coords(rem(mul(V, V), Bstar), basis)[-2:]
    assert rho == r3 and eta == -coeff(rem(Lstar, M), 3)
    return f, Bstar, V, M, H, r, j, k, rho, eta


def lift(p, data, alpha):
    f, Bstar, V, M, H, r, j, k, rho, eta = data
    assert rho * alpha * alpha + (2 * eta - j) * alpha - 2 * k == 0
    d = (j - alpha * rho) * F(1, 2)
    Bd = add(Bstar, scale(d, x3))
    _, Jd, _ = expand(f, Bd)
    Ld = rem(Bd, V)
    Z = sub(V, scale(alpha, H))
    W = [one, x, x2, H, V]
    raw = sub(Jd, scale(alpha, rem(mul(V, Z), Bd)))
    (gamma0, delta0), T0 = split(raw, [mul(x2, Z), mul(x, Z)])
    Tred = sub(T0, scale(coeff(T0, 8), V))
    assert len(Tred) <= 7
    direction = sub(scale(alpha, r), Ld)
    pivot = coeff(rem(direction, H), 3)
    if not (alpha and rho and pivot):
        return {"rho": rho, "pivot": pivot, "alpha": alpha}
    beta = coeff(rem(Tred, H), 3) / F(pivot)
    cs = coords(sub(Tred, scale(beta, direction)), W[:4] + [mul(x2, H), mul(x, H)])
    e, f1 = (cs[-2] / F(alpha), cs[-1] / F(alpha))
    Be = add(Bd, scale(e, x2), scale(f1, x))
    _, Je, Ee = expand(f, Be)
    assert coeff(Je, 11) == alpha * rho
    c = coeff(Ee, 11) / F(alpha * rho)
    B = add(Be, [c])
    _, J, E = expand(f, B)
    gamma, delta = gamma0 - 2 * e, delta0 - 2 * f1
    T = lin([alpha, beta, gamma, delta], [V, M, x2, x])
    assert not split(sub(J, rem(mul(T, Z), B)), W)[1]
    residual = split(E, W)[1]
    assert not coeff(residual, 11)
    six = tuple(coeff(residual, i) for i in (10, 9, 7, 6, 5, 3))
    assert residual == lin(six, [xm(i) for i in (10, 9, 7, 6, 5, 3)])
    result = dict(rho=rho, pivot=pivot, alpha=alpha, B=B, residual=six)
    if not any(six):
        result["theta"] = recover_circuit(p, B, alpha, beta, gamma, delta)
    return result


SAMPLE = [-1, 2, -1, -2, -2, 1, 0, 0, 1, -2, 0, 0, 0, -1, 2, -2,
          -1, 0, -1, -1, 1, -2, -2, -1, -1, -2, 1, 2, 2, 2, 2, -2, 1]


def run(theta, verbose=True):
    p, B = circuit(theta, True)
    data = high_data(p, [coeff(B, i) for i in (10, 9, 8, 6, 5, 4)])
    f, _, V, _, _, _, j, k, rho, eta = data
    alpha = coeff(expand(f, B)[1], 11) / F(rho)
    other = (j - 2 * eta) / F(rho) - alpha
    result, alternate = lift(p, data, alpha), lift(p, data, other)
    assert result["theta"] == theta
    if verbose:
        print("theta =", theta)
        print("P (low to high) =", p)
        print("B (low to high) =", list(map(str, B)))
        print("quadratic (a2,a1,a0) =", tuple(map(str, (rho, 2 * eta - j, -2 * k))))
        print("primary: alpha, pivot, six residuals =", str(alpha), str(result["pivot"]),
              tuple(map(str, result["residual"])))
        print("companion: alpha, pivot, six residuals =", str(other), str(alternate["pivot"]),
              tuple(map(str, alternate.get("residual", ()))))
        print("original 33 entries recovered exactly")
    return result, alternate


def mod101(v):
    v = F(v)
    return v.numerator * pow(v.denominator, -1, 101) % 101


def translate(p, s):
    return trim(sum(p[k] * comb(k, i) * s ** (k - i) for k in range(i, len(p)))
                for i in range(len(p)))


def remainder_cubic(f, B, alpha):
    V, J, E = expand(f, B)
    M = quo(B, V)
    K, R = divide(mul(M, J), B)
    assert coeff(J, 11) and alpha
    ell = -coeff(R, 11) / F(coeff(J, 11))
    D = add(M, [ell])
    cubic = [E, scale(-1, rem(mul(D, J), B)),
             add(rem(mul(mul(D, D), V), B), mul(D, K)),
             scale(-1, mul(D, add(M, [2 * ell])))]
    return D, ell, cubic


def det3(a):
    (j, k, l), (m, n, p), (r, s, t) = a
    return j * (n * t - p * s) - k * (m * t - p * r) + l * (m * s - n * r)


def five_residuals(centered_f, five):
    """The square five-variable system on its open chart, over the rationals.

    centered_f must be monic with coefficient of x^31 zero. Inputs in order:
    b10, b9, b8, zeta=b5, alpha. The result is (five residuals, candidate B).
    ZeroDivisionError indicates the chart denominator vanishes, not an empty fiber.
    """
    assert coeff(centered_f, 32) == 1 and not coeff(centered_f, 31)
    a10, a9, a8, zeta, alpha = map(F, five)
    ref = high_data(centered_f, [a10, a9, a8, 0, 0, 0])
    _, Bstar, V, _, _, _, j, k, rho, eta = ref
    L = rem(Bstar, V)
    h = coeff(L, 5) + 3 * zeta
    xi = (rho * alpha ** 2 + (2 * eta - j) * alpha - 2 * k - 4 * zeta * coeff(L, 6)) / (4 * h)
    data = high_data(centered_f, [a10, a9, a8, xi, zeta, 0])
    base = lift(centered_f, data, alpha)
    if "B" not in base:
        raise ZeroDivisionError("the Euclidean reconstruction pivot vanishes")
    B = base["B"]
    D, _, cubic = remainder_cubic(centered_f, B, alpha)
    W = [one, x, x2, data[4], data[2]]
    reduced = [split(v, W)[1] for v in cubic]
    indices = (10, 9, 7, 6, 5, 3)
    rows = [[coeff(v, i) for v in reduced] for i in indices]
    selected = (0, 2, 3)
    mat = [rows[i][1:] for i in selected]
    rhs = [-rows[i][0] for i in selected]
    pivot = det3(mat)
    z = [det3([[rhs[i] if k == j else v for k, v in enumerate(row)]
               for i, row in enumerate(mat)]) / F(pivot) for j in range(3)]
    eq = [z[1] - z[0] ** 2, z[2] - z[0] ** 3]
    eq.extend(rows[i][0] + sum(v * u for v, u in zip(rows[i][1:], z)) for i in (1, 4, 5))
    return tuple(eq), add(B, scale(z[0], D))


def cubic_check(theta):
    p, B = circuit(theta, True)
    high = [coeff(B, i) for i in (10, 9, 8, 6, 5, 4)]
    data = high_data(p, high)
    f, _, V, M, H, _, j, _, rho, eta = data
    first = coeff(expand(f, B)[1], 11) / F(rho)
    second = (j - 2 * eta) / F(rho) - first
    for alpha in [first, second]:
        base = lift(p, data, alpha)["B"]
        D, ell, cubic = remainder_cubic(f, base, alpha)
        W = [one, x, x2, H, V]
        rows = []
        for step in range(6):
            datum = high_data(p, high[:-1] + [high[-1] + step])
            res = lift(p, datum, alpha)
            moved = add(base, scale(step, D))
            assert res["B"] == moved
            val = lin([step ** i for i in range(4)], cubic)
            assert val == expand(f, moved)[2]
            residual = split(val, W)[1]
            assert res["residual"] == tuple(coeff(residual, i) for i in (10, 9, 7, 6, 5, 3))
            rows.append(res["residual"])
        differences = []
        for order in range(5):
            differences.append(rows[0])
            rows = [tuple(v - u for u, v in zip(a, b)) for a, b in zip(rows, rows[1:])]
        assert not any(differences[4])
        mat = [[mod101(differences[j][i]) for j in (1, 2, 3, 0)] for i in range(6)]
        m3 = determinant([mat[i][:3] for i in (0, 2, 3)]) % 101
        m4 = determinant(mat[:4]) % 101
        print("cubic: alpha, ell, minor3, minor4 =", str(alpha), str(ell), m3, m4)
        if alpha == first:
            assert m3 and not m4
        else:
            assert m4


def centered_check():
    p, raw_B = circuit(SAMPLE, True)
    shift = -F(p[31], 32 * p[32])
    f = translate(scale(F(1, p[32]), p), shift)
    B = translate(raw_B, shift)
    hi = [coeff(B, i) for i in (10, 9, 8, 6, 5, 4)]
    ref = high_data(f, hi[:3] + [0, 0, 0])
    _, Bstar, V, M, H, _, j, k, rho, eta = ref
    L = rem(Bstar, V)
    a10, a9 = hi[:2]
    assert rho == 40 * (a10 - F(3, 8) * f[30]) * (a9 - F(3, 8) * f[29]) + (8 * f[27] - 7 * f[30] * f[29]) / F(24)
    alpha = coeff(expand(f, B)[1], 11) / F(rho)
    h, hp = coeff(L, 5) + 3 * hi[4], coeff(L, 6) + 3 * hi[3]
    assert h * hp == coeff(L, 5) * coeff(L, 6) + F(3, 4) * (rho * alpha**2 + (2 * eta - j) * alpha - 2 * k)
    equations, recovered_B = five_residuals(f, [*hi[:3], hi[4], alpha])
    assert not any(equations) and recovered_B == B
    print("centered: h, h', five residuals =", str(h), str(hp), tuple(map(str, equations)))
    print("centered: recovering the original B by inverse translation =", translate(recovered_B, -shift) == raw_B)
    alternate, _ = five_residuals(f, [*hi[:3], hi[4], F(-2)])
    assert any(alternate)


def nonmonic_check():
    theta = SAMPLE[:]
    theta[32], theta[0], theta[5], theta[14] = 3, 2, 3, 4
    p, B = circuit(theta, True)
    f = scale(F(1, p[-1]), p)
    shift = -F(f[31], 32)
    centered_f, centered_B = translate(f, shift), translate(B, shift)
    high = [coeff(centered_B, i) for i in (10, 9, 8, 6, 5, 4)]
    rho = high_data(centered_f, high)[8]
    alpha = coeff(expand(centered_f, centered_B)[1], 11) / F(rho)
    equations, got = five_residuals(centered_f, [*high[:3], high[4], alpha])
    assert not any(equations) and got == centered_B
    assert run(theta, False)[0]["theta"] == theta
    V, _, _ = expand(f, B)
    M, L = divide(B, V)
    H, r = divide(V, M)
    for sigma in [F(3, 2), F(-2)]:
        moved = add(B, scale(sigma, V))
        new_V, _, _ = expand(f, moved)
        new_M, new_L = divide(moved, new_V)
        new_H, new_r = divide(new_V, new_M)
        assert new_V == add(V, scale(-2 * sigma, H), [3 * sigma ** 2])
        assert new_M == add(M, [3 * sigma]) and new_H == add(H, [-5 * sigma])
        assert new_r == add(r, scale(5 * sigma, sub(M, H)), [18 * sigma ** 2])
        assert new_L == add(L, scale(-2 * sigma, r), scale(3 * sigma ** 2, sub(scale(2, H), M)), [-9 * sigma ** 3])
    print("second target with leading coefficient 3: five equations, 33 entries, octavic transport verified")


def special_loci():
    odd_coordinates = {0, 2, 3, 4, 7, 9, 13, 16, 21, 26}
    fixed = [0 if j in odd_coordinates else v for j, v in enumerate(SAMPLE)]
    fixed_matrix = dual_jacobian(fixed)
    cols = [1, 5, 6, 8, 10, 11, 12, 14, 15, 17, 18, 19, 20, 22, 25, 27, 32]
    fixed_det = determinant([[fixed_matrix[i][j] for j in cols] for i in range(0, 33, 2)]) % 101
    print("even subspace: 17-row minor mod 101 =", fixed_det)
    assert fixed_det == 27
    for t in [F(-2), F(0), F(3, 7)]:
        theta = [F(0)] * 33
        theta[1], theta[6] = F(-1, 2), F(1, 4) + t
        theta[11], theta[12], theta[15] = -t / 4, -t, F(1, 4)
        theta[23], theta[24], theta[32] = -t / 4, -t, 1
        assert circuit(theta) == xm(32)
    p, B = circuit(SAMPLE, True)
    high = [coeff(B, i) for i in (10, 9, 8, 6, 5, 4)]
    perturbed = add(p, scale(4, xm(19)))
    *_, j, k, rho, eta = high_data(perturbed, high)
    discriminant = (2 * eta - j) ** 2 + 8 * rho * k
    assert discriminant == -15
    print("perturbing p19 by 4 at fixed high coordinates: discriminant =", str(discriminant))


if __name__ == "__main__":
    jac = jacobian(SAMPLE)
    dual = dual_jacobian(SAMPLE)
    assert [[v % 101 for v in row] for row in jac] == dual
    det = determinant(jac)
    print("det(J), det(J) mod 101 =", det, det % 101)
    assert det == -118044999505685232 and determinant(dual) % 101 == 87
    run(SAMPLE)
    cubic_check(SAMPLE)
    centered_check()
    nonmonic_check()
    special_loci()
