"""Rational differential identities for the moving-basis quartic limit."""

from flint import fmpq as Q
from flint import fmpq_mat as Mat
from flint import fmpq_poly as T

z = T([0, 1])
one = T([1])


def P(v):
    return v if isinstance(v, T) else T([v])


def mul(f, g):
    result = [T() for _ in range(len(f) + len(g) - 1)]
    for i, x in enumerate(f):
        for j, y in enumerate(g):
            result[i + j] += x * y
    return result


def data(shape, W):
    a, b, c, d, e = map(P, shape)
    G = [e, d, c, b, a, one]
    Y = [P(w) for w in W] + [T(), one]
    R = Y.copy()
    F = [T() for _ in range(7)]
    for i in reversed(range(7)):
        F[i] = R[i + 5]
        for j in range(6):
            R[i + j] -= F[i] * G[j]
    m, l, s, r = R[:4]
    B = b - a * a / 2
    gamma = c - a * b + a**3 / 3
    delta = d - a * c - b * b / 2 + a * a * b - a**4 / 4
    S = s + a * r / 2
    L = l + r * b / 2 - 3 * a * a * r / 8 - 3 * a * S / 2
    C = gamma + 3 * a * B / 2
    D = delta - a * gamma / 2 + a * a * B / 8 - B * B / 4
    Va = -m + (a * r + 3 * S / 2) * B - r * C / 2
    # Newton sums over the five roots, with multiplicity.
    moments = [P(5)]
    for k in range(1, 13):
        u = k * G[5 - k] if k <= 5 else T()
        moments.append(
            -u
            - sum((G[5 - i] * moments[k - i] for i in range(1, min(k - 1, 5) + 1)), T())
        )
    V = (
        sum((u * moments[i + 1] / (i + 1) for i, u in enumerate(mul(F, G))), T())
        - a * m
        + r * B**2 / 4
    )
    if R[4][0] == 0:
        # If R4 changes we must subtract dR4 from dY at coefficient four.
        linear = (
            sum(u[1] * moments[i + 1][0] / (i + 1) for i, u in enumerate(Y))
            - R[4][1] * moments[5][0] / 5
        )
        assert V[1] == linear + Va[0] * a[1] + B[0] * L[1] + C[0] * S[1] + D[0] * r[1]
    return {
        "a": a,
        "b": b,
        "c": c,
        "d": d,
        "e": e,
        "F": F,
        "G": G,
        "R": R,
        "m": m,
        "l": l,
        "s": s,
        "r": r,
        "S": S,
        "L": L,
        "B": B,
        "C": C,
        "D": D,
        "Va": Va,
        "V": V,
        "rows": [a, R[4], r, S, L],
    }


def solve(X, u):
    return X.solve(Mat(len(u), 1, u)).entries()


def flow(center):
    start = [P(v) for v in center]
    pure = [0] * 10
    cols = [
        data([x + z * int(i == k) for i, x in enumerate(start)], pure)["rows"]
        for k in range(5)
    ]
    mat = Mat([[col[j][1] for col in cols] for j in range(5)])
    direction = start.copy()
    for order in (1, 2, 3):
        err = [-q[order] for q in data(direction, pure)["rows"]]
        if order == 1:
            err[0] += Q(2, 3)
        step = solve(mat, err)
        direction = [w + t * z**order for w, t in zip(direction, step, strict=True)]
    f = data(direction, pure)
    assert f["rows"][1][0] == 0
    for row in f["rows"][1:]:
        assert all(row[i] == 0 for i in (1, 2, 3))
    return start, mat, f


def inverse(start, X, flowjet, W):
    target = [z * w for w in W]
    rhs = [-v[1] for v in data(start, target)["rows"]]
    r, S, a = flowjet["r"][0], flowjet["S"][0], flowjet["a"][0]
    rhs[4] += 2 * r
    V = data([v + z * w for v, w in zip(start, solve(X, rhs), strict=True)], target)
    assert [v[1] for v in V["rows"]] == [0, 0, 0, 0, 2 * r]

    def eq(lam, alpha):
        def B(v):
            return V[v][1] + 2 * lam * flowjet[v][2] + alpha * flowjet[v][3]

        L = B("B")
        A = B("Va")
        return [
            L - 2 - 8 * lam / 9,
            A - (2 - lam) * S - r * (a + a * lam / 18 + alpha / 162 - W[8] / 2),
        ]

    zero = eq(Q(0), Q(0))
    E = eq(Q(1), Q(0))
    F = eq(Q(0), Q(1))
    H = Mat([[x - z, y - z] for x, y, z in zip(E, F, zero, strict=True)])
    lam, alpha = solve(H, [-v for v in zero])
    assert eq(lam, alpha) == [0, 0]

    def tilt(x, y):
        return x[1] + 2 * lam * y[2] + alpha * y[3]

    def B(v):
        return tilt(V[v], flowjet[v])

    rP = (
        B("D")
        + 2 * flowjet["B"][0]
        - a * a / 2
        + a * W[8] / 2
        - lam * a * a / 36
        - alpha * a / 162
    )
    sP = B("C") - 2 * a + a * lam
    A1 = 3 * sP / 2 - W[8] / 2 + alpha / 6
    C1 = W[7] - rP
    f3 = V["F"][3][1] + 2 * lam * flowjet["F"][3][2] + alpha * flowjet["F"][3][3]
    g3 = V["G"][3][1] + 2 * lam * flowjet["G"][3][2] + alpha * flowjet["G"][3][3]
    j = a - flowjet["b"][1] / 2
    m = Q(1, 6) - flowjet["b"][2] / 2
    ell = (f3 + a * g3 + 2 * alpha * m / 3 + 4 * lam * j / 3) / 2
    return lam, alpha, ell, A1, C1, V, H.det()


def old(jets, W):
    def layer(name, d):
        return T([v[d] for v in jets[name]])

    F, G, F1, G1, F2, G2 = [layer(n, d) for d in range(3) for n in ("F", "G")]
    a, b, r, s = G[4], G[3], jets["r"][0], jets["s"][0]
    j = a - jets["b"][1] / 2
    m = Q(1, 6) - jets["b"][2] / 2
    h = -Q(1, 3)
    assert (F1 * G + G1 * F + r * (h * z * z + j * z) + s * z).degree() <= 0
    assert (F2 * G + G2 * F + F1 * G1 + r * m * z).degree() <= 0
    cols = (
        [z**i * G for i in range(5)]
        + [z**i * F for i in range(4)]
        + [F1 * G2 + F2 * G1, 2 * F1 * G1 - r * z / 3 + 7 * s / 3, T([r])]
    )
    X = Mat(
        [[p[k] for p in cols] for k in range(10)]
        + [
            [0] * 8 + [1, 0, -Q(4, 3), 0],
            [0, 0, 0, 1, 0, 0, 0, 0, a, 2 * m / 3, 4 * j / 3, -2],
        ]
    )
    rhs = T(W) - r * z - s
    result = solve(X, [rhs[k] for k in range(10)] + [2, 0])
    F3, G3, alpha, lam, ell = T(result[:5]), T(result[5:9]), *result[9:]
    u = z
    B = 2 * a * a - b + a * u
    c0 = F1[3] + (a + u) * G1[3] - h * B - j * u
    d0 = F2[3] + (a + u) * G2[3] - u * m - h * (2 * j + u)
    L2 = (
        u * ell
        + B * (1 - lam / 3)
        + alpha * (2 * j * m + u * m + d0 * h)
        + 2 * lam * (j * j + u * j + c0 * h)
    )
    D = F3[2] + (a + u) * G3[2] - L2
    guard = 1 + 77 * lam / 9
    # u=x-a and P'=P+a*u/2+a^2/4
    A1 = D[1] + a * guard / 2
    C1 = D[0] - a * D[1] - a * a * guard / 4
    return lam, alpha, ell, A1, C1, F3, G3


def check(center):
    start, X, jets = flow(center)
    for i in range(10):
        W = [Q(int(i == k)) for k in range(9)] + [Q(4)]
        a = inverse(start, X, jets, W)
        b = old(jets, W)
        assert a[:5] == b[:5]
        lam, alpha, _, _, _, V, _ = a
        for f, v in zip(("F", "G"), b[5:], strict=True):
            assert (
                T(
                    [
                        x[1] + 2 * lam * y[2] + alpha * y[3]
                        for x, y in zip(V[f], jets[f], strict=True)
                    ]
                )
                == v
            )
    print("shape", center, "determinants", X.det(), a[6], "10 targets matched")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    check([-2, 2, 0, 1, -1])
    check([-1, 1, 0, -1, -1])
