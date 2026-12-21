"""A nine-equation contraction for the degree-44 monomial head.

Uses only python-flint. Coefficients of ordinary polynomials are ascending.
Formal Laurent series at infinity use increasing drops.
"""

from flint import arb, arb_mat, arb_series, ctx

if not __debug__:
    raise RuntimeError("enable assertions")

ctx.prec = 320
ctx.cap = 2

seed = [
    "0.24700227287970591",
    "-0.08016722742002665",
    "0.15865692159993217",
    "-0.14490800773052034",
    "0.2219931243533893",
    "2.607148395746777",
    "0.04921340089679352",
    "-0.8959852820184345",
    "0.051284582987965885",
]


def add(*args):
    out = [0] * max(len(a) for a in args)
    for a in args:
        for i, z in enumerate(a):
            out[i] += z
    return out


def scale(a, z):
    return [v * z for v in a]


def mult(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, z in enumerate(a):
        for j, w in enumerate(b):
            out[i + j] += z * w
    return out


def sq(a):
    return mult(a, a)


def red(a, *basis):
    for b in basis:
        a = add(a, scale(b, -a[len(b) - 1]))
    return a


def head(z):
    e, b4, b2, b1, b0, t, q, x, y = z
    d, u, v = -1, 0.75, -0.75 * e
    w = -21 * e / 16
    h = w - u * e - v * d + 2 * d * e
    U, V = u - 2 * d, v - 2 * e
    L = [0, e, d, 0, 1]
    S = [b0, b1, b2, w, b4, v, u, 0, 1]

    # J = X^24 (S/X^8)^(-2/3). Direct binomial expansion.
    E = [0, 0, u, v, b4, w, b2, b1, b0]
    binom = arb(1)
    power = [1]
    J = [1]
    for n in range(1, 14):
        power = mult(power, E)[:28]
        binom *= arb(1 - 3 * n) / (3 * n)
        J = add(J, scale(power, binom))
    P = J[24::-1]

    # Mean M as S L + a S + a polynomial of degree <=6.
    SL = mult(S, L)
    a = (P[20] - sq(SL)[20]) / 2
    tmp = add(P, scale(sq(add(SL, scale(S, a))), -1))
    A, B = tmp[18] / 2, tmp[17] / 2
    h3 = tmp[15] / 2 - (u + d) * B - (v + e) * A
    r = (h3 - e * A - d * B) / h
    s1, s2 = r * U - A, r * V - B
    H = add(S, scale(L, -r), [-b0, -s2, -s1])
    T = mult(H, L)
    M0 = add(T, scale(H, a + r))

    # Match rows 16, 14, 13 and 11 simultaneously before dividing by V.
    rr = add(P, scale(sq(M0), -1))
    x0 = rr[14] / 2 - u * rr[16]
    y0 = rr[13] / 2 - v * rr[16]
    beta = ((v + e) * x0 + (u + d) * y0 + (w + u * v) * rr[16] - rr[11] / 2) / h
    K = 2 * beta - rr[16]
    M = add(M0, scale(L, beta), [0, y0 + V * beta, x0 + U * beta])
    Ht = add(H, scale(L, t))
    rr = red(add(sq(M), scale(P, -1), scale(sq(Ht), -K)), T)
    c, f = rr[10] / 2, rr[9] / 2
    Dn = add(scale(Ht, K), [0, f, c])
    base = add(sq(M), scale(sq(Dn), -1 / K))
    test = red(add(base, scale(P, -1)), T, H)

    # Compute the second mark by squaring the proposed factors directly.
    # The degree-20 coordinate is obtained from C(P+bC)=X^44.
    b = q / 2
    C = [1]
    for k in range(1, 27):
        term = sum(P[24 - i] * C[k - i] for i in range(1, min(24, k) + 1))
        term += b * sum(C[i] * C[k - 4 - i] for i in range(k - 3))
        C.append(-term)
    pp = 1 + x + x * x
    Dpn = add(
        scale(H, K * pp),
        scale(L, K * (t + x * y)),
        [0, f + K * x * (1 + x) * s2, c + K * x * (1 + x) * s1],
    )
    second = add(sq(add(M, scale(S, q * x))), scale(sq(Dpn), -1 / (K * pp)))
    delta = red(add(second, scale(base, -1), scale(C[20::-1], -2 * q * x)), T, H)
    rows = [test[i] for i in [7, 6, 5, 3]] + [J[25], K - q * q]
    rows += [delta[i] for i in [6, 5, 3]]
    data = {
        "A": A,
        "B": B,
        "K": K,
        "h": h,
        "r": r,
        "s1": s1,
        "s2": s2,
        "P": P,
        "H": H,
        "T": T,
        "L": L,
        "C": C,
        "J": J,
        "b": b,
        "pp": pp,
        "test": test,
        "delta": delta,
        "c": c,
        "f": f,
    }
    return rows, data


def system(z):
    cols = []
    for i in range(9):
        jet = [arb_series([v, int(i == j)]) for j, v in enumerate(z)]
        vals, _ = head(jet)
        cols.append([r[1] for r in vals])
    return arb_mat([[r[0]] for r in vals]), arb_mat(cols).transpose()


def contract():
    z = [arb(v).mid() for v in seed]
    for _ in range(5):
        vals, jac = system(z)
        step = jac.solve(vals).entries()
        z = [(a - b).mid() for a, b in zip(z, step)]
    radius = arb(2) ** -90
    box = [v + arb(0, radius) for v in z]
    vals, jac = system(z)
    Y = jac.inv()
    _, deriv = system(box)
    I = arb_mat([[int(i == j) for i in range(9)] for j in range(9)])
    error = max(abs(a).upper() for a in (Y * vals).entries())
    defect = max(sum(abs(a) for a in row).upper() for row in (I - Y * deriv).tolist())
    print("Center", *(v.str(17) for v in z))
    print("Error", error.str(8), "defect", defect.str(8))
    assert error < radius / 4 and defect < arb(1) / 4
    return box


def check(box):
    eq, v = head(box)
    assert all(0 in a for a in eq)
    A, B, K, J, pp = (v[k] for k in ["A", "B", "K", "J", "pp"])
    print("A, B, K, h, p", *(a.str(12) for a in [A, B, K, v["h"], pp]))
    assert A < -1 and B > 0 and K > arb(1) / 500 and pp > 0
    assert box[6] > 0 and box[7] < 0 and v["h"] < -1
    print(
        "c26, c27, B*c26-A*c27",
        *(a.str(12) for a in [J[26], J[27], B * J[26] - A * J[27]]),
    )
    assert J[26] > 0 and B * J[26] - A * J[27] > arb(1) / 400
    for kind in ["test", "delta"]:
        assert all(0 in arb(x) for i, x in enumerate(v[kind]) if i not in [4, 2, 1, 0])

    # The remaining six equations of the final multiplication.
    P, C, b, H, T, L = (v[k] for k in ["P", "C", "b", "H", "T", "L"])
    R = [1]
    for k in range(1, 15):
        R.append(
            C[k]
            - sum(
                (P[24 - i] + (2 * b * C[i - 4] if i >= 4 else 0)) * R[k - i]
                for i in range(1, k + 1)
            )
        )

    def coeff(U, i):
        return sum(a * R[i + j - 4] for j, a in enumerate(U) if 0 <= i + j - 4)

    basis = [T, H, L, [0, 0, 1], [0, 1], [1]]
    mat = arb_mat([[coeff(a, i) for a in basis] for i in range(1, 7)])
    print("Catalan tail determinant", mat.det().str(16))
    assert abs(mat.det()) > arb(1) / 400
    w = mat.solve(arb_mat([[C[20 + i]] for i in range(1, 7)])).entries()
    U = add(*(scale(a, r) for a, r in zip(basis, w, strict=True)))
    V = [coeff(U, -k) for k in range(9)]
    G = add(C[20::-1], scale(V, -1))
    F = add(P, scale(G, b), U, [w[0] * w[0]])
    prod = mult(F, G)
    assert 1 in prod[44] and all(0 in arb(y) for y in prod[18:44])
    print("First unforced row 17", prod[17].str(13))


if __name__ == "__main__":
    check(contract())
