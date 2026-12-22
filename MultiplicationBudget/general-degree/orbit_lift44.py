"""Rational checks of the ten-orbit identities by direct coprime factor lifting.
Python >= 3.10 and python-flint. No log expansion of the annular factors.
"""

from flint import fmpq as Q
from flint import fmpq_mpoly_ctx as Ring
from flint import fmpq_poly as Poly

losses = [i for i in range(4, 18) if i != 5]
names = [
    "l",
    "m",
    "u",
    "v",
    "h",
    "c",
    "a",
    "b",
    "alpha",
    "beta",
    "z",
    "eta",
    "w",
    "d",
    "e",
    "r",
    "x",
    "y",
] + [f"y{i}" for i in losses]
R = Ring.get(names)
l, m, u, v, h, c, a, b, alpha, beta, z, eta, w, d, e, r, x, y, *labels = R.gens()
ID = {name: i for i, name in enumerate(names)}
Y = dict(zip(losses, labels, strict=True))
zero, one = R.constant(0), R.constant(1)
X = Poly([0, 1])
F0 = X**24 - 2 * X**14 + 2 * X**4
G0 = X**20 + 2 * X**10 + 2
assert F0 * G0 == X**44 + 4 * X**4
common, invf, invg = F0.xgcd(G0)
assert common == 1
split = []
for k in range(44):
    p = (X**k * invg) % F0
    q = (X**k * invf) % G0
    assert p * G0 + q * F0 == X**k
    split.append((p, q))
assert -split[12][0][22] == -split[8][0][18] == Q(1, 8)
assert not split[12][0][18] and not split[8][0][22]
p = 4 * invg
q = 4 * invf
assert p == X**20 / 2 - 3 * X**10 / 2 + 2 and q == -(X**16) / 2 - X**6 / 2
assert (-p * q * invf) % G0 == 3 * X**12 / 8 + 5 * X**2 / 16


def plus(*pairs):
    out = {}
    for coef, item in pairs:
        for idx, val in item.items():
            out[idx] = out.get(idx, zero) + coef * val
    return {i: t for i, t in out.items() if t}


def mul(A, B):
    vals = {}
    for r, pr in A.items():
        for s, ps in B.items():
            vals[r + s] = vals.get(r + s, zero) + pr * ps
    return {i: t for i, t in vals.items() if t}


def shift(P, r):
    return {i + r: x for i, x in P.items()}


def cf(P, r):
    return P.get(r, zero)


L = {4: one, 2: l, 1: m}
H = plus((1, mul(L, L)), (1, mul(L, {2: u, 1: v})), (1, {3: h, 2: a, 1: b}), (c, L))
T = mul(H, L)
K = plus((1, L), (1, {2: alpha, 1: beta, 0: z}))
W = plus((eta, T), (w, H))
H2 = mul(H, H)
Ytop = mul(mul(H2, H2), mul(L, mul(L, L)))
V = [
    mul(T, T),
    mul(T, H),
    H2,
    shift(T, 2),
    shift(T, 1),
    T,
    shift(H, 3),
    shift(H, 2),
    shift(H, 1),
    H,
    shift(L, 2),
    shift(L, 1),
    L,
    {3: one},
]


def direct(P, stop=3):
    out = {}
    for entry in V:
        j = max(entry)
        if j < stop:
            break
        out[j] = cf(P, j)
        P = plus((1, P), (-out[j], entry))
    return out, P


def residue(P):
    for j in range(max(P), 7, -1):
        if cf(P, j):
            P = plus((1, P), (-cf(P, j), shift(H, j - 8)))
    return cf(P, 7)


def lift():
    f = [{i: one * q for i, q in enumerate(F0.coeffs()) if q}]
    g = [{i: one * q for i, q in enumerate(G0.coeffs()) if q}]
    for n in range(1, 18):
        rhs = {44 - n: cf(Ytop, 44 - n) + Y.get(n, zero)}
        if n <= 4:
            rhs[4 - n] = 4 * cf(K, 4 - n)
        if n <= 14:
            rhs[14 - n] = -4 * cf(W, 14 - n)
        rhs = plus((1, rhs), *[(-1, mul(f[j], g[n - j])) for j in range(1, n)])
        a0, b0 = {}, {}
        for k, t in rhs.items():
            for out, lin in zip((a0, b0), split[k], strict=True):
                for i, q0 in enumerate(lin.coeffs()):
                    if q0:
                        out[i] = out.get(i, zero) + t * q0
        assert plus((1, rhs), (-1, mul(a0, g[0])), (-1, mul(b0, f[0]))) == {}
        assert all((j + n - 24) % 10 == 0 for j in a0)
        assert all((j + n - 20) % 10 == 0 for j in b0)
        f.append(a0)
        g.append(b0)
    return f, g


def unscale(rows, deg, order):
    return {
        j: t
        for i, row in enumerate(rows)
        for j, t in row.items()
        if i + j == deg + 10 * order and t
    }


def change(t, **kw):
    return t.compose(*(kw.get(s, v) for s, v in zip(names, R.gens(), strict=True)))


def limit(t):
    return change(t, m=zero, beta=zero, eta=-alpha)


def log(entries, deg):
    # Logarithmic drops only at infinity. No large-root log formula.
    co = [cf(entries, deg - i) for i in range(6)]
    assert co[0] == 1
    a = [zero]
    for i in range(1, 6):
        a.append(co[i] - sum((j * a[j] * co[i - j] for j in range(1, i)), zero) / i)
    return a


def get_limits():
    f, g = lift()
    assert unscale(f, 24, -2) == plus((2, K))
    assert unscale(g, 20, -2) == {0: 2 * one}
    k1 = cf(g[10], 0) / 2
    F1 = unscale(f, 24, -1)
    G1 = unscale(g, 20, -1)
    P = plus((1, G1), (-2 * k1, {0: one}))
    U = plus((-1, F1), (-2 * k1, K))
    assert U == plus((1, mul(K, P)), (2, W))
    F2 = plus((1, unscale(f, 24, 0)), (k1, F1))
    G2 = plus((1, unscale(g, 20, 0)), (-k1, G1))
    F3 = plus((1, unscale(f, 24, 1)), (k1, unscale(f, 24, 0)))
    assert not cf(U, 13) and not cf(P, 9)
    # Log drops of G through first order in epsilon.
    Gtop = unscale(g, 20, 0)
    gl, hl, ll = log(Gtop, 20), log(H, 8), log(L, 4)
    assert not gl[1]
    assert gl[2] - 2 * hl[2] - ll[2] == (-alpha - eta) / 2
    assert gl[3] - 2 * hl[3] - ll[3] == -beta / 2
    assert (
        gl[5] - 2 * hl[5] - ll[5]
        == (l * beta + alpha * m + alpha * beta + eta * (m / 2 + 3 * beta / 4)) / 2
    )
    G3 = unscale(g, 20, 1)
    rates = {}
    # The differential of the formal logarithm is division by Gtop.
    for i in range(1, 6):
        rates[i] = cf(G3, 20 - i) - sum(
            rates[j] * cf(Gtop, 20 - (i - j)) for j in range(1, i)
        )
        assert rates[i].derivative(ID[f"y{i + 10}"]) == -Q(1, 4)
    assert residue(P) == m - beta / 2
    assert not residue(G2).derivative(ID["y13"])
    assert not residue(G2).derivative(ID["y17"])
    print("Coprime factorization lifted through t^17 and all four log rows checked")
    return P, U, F2, G2, F3, rates


def deriv(q, j):
    return q.derivative(ID[f"y{j}"])


def check(P, U, F2, G2, F3, rates):
    p0, pr = direct(P)
    u0, _ = direct(U)
    f0, fr = direct(F2, 9)
    g0, _ = direct(G2, 9)
    f3 = direct(F3, 17)[1][17]
    assert p0[10] == 2 and p0[9] == 0 and p0[8] == l - alpha / 2 - eta
    assert limit(p0[5]) == limit(cf(pr, 7)) == 0
    assert u0[14] == 2 and u0[13] == 0
    assert u0[11] == m + 3 * beta / 2
    assert (
        u0[9] == l * m / 2 + 3 * l * beta / 4 - 3 * m * alpha / 4 - 3 * alpha * beta / 8
    )
    assert all(not limit(fr[j]) for j in (22, 21, 19))
    assert limit(fr[17] - residue(U)) == limit(residue(U) - p0[3] + p0[6] * v) == 0
    assert deriv(f3, 17) == Q(1, 4)
    assert not deriv(residue(F2), 17)
    # Use the unnormalized free y_i directly. The last five upper entries
    # have independent half-pivots in d,e,r3,x,y of the paper.
    pivot = {}
    for j, target, coeff in [
        (4, d, p0[6]),
        (6, e, p0[4]),
        (7, r, p0[3]),
        (8, x, pr[2]),
        (9, y, pr[1]),
    ]:
        assert deriv(coeff, j) == Q(1, 2)
        assert all(not deriv(coeff, i) for i in losses if i > j)
        pivot[f"y{j}"] = Y[j] + 2 * (target - change(limit(coeff), **pivot))

    def adapted(p):
        return change(limit(p), **pivot)

    assert adapted(fr[17]) == r - d * v
    assert adapted(fr[18]).derivative(ID["e"]) == 1 and not adapted(fr[18]).derivative(
        ID["y"]
    )
    assert adapted(fr[15]).derivative(ID["y"]) == 1
    assert not any(deriv(adapted(fr[i]), j) for i in (18, 17, 15) for j in losses)
    print(
        "Free high coefficients, both residue tests and the seventeenth-row pivot checked"
    )
    spec = {"h": alpha * v, "r": d * v}

    def sb(p):
        return change(adapted(p), **spec)

    spec["e"] = e - sb(fr[18])
    spec["y"] = y - sb(fr[15])
    assert not any(sb(fr[i]) for i in (18, 17, 15))
    Cstar = (-8 * d * alpha - 4 * l * l * alpha + alpha**3 - 16 * w) / 16
    assert sb(f0[20]) == d + l * l / 4 - l * alpha / 2 + 7 * alpha * alpha / 16 + z
    assert sb(g0[16]) == d + l * l / 4 + 3 * alpha * alpha / 16
    assert (sb(g0[14]), sb(g0[13]), sb(g0[11])) == (Cstar, 0, v * Cstar)
    assert [-sb(u0[j]) for j in (14, 13, 11, 10, 9, 5, 3)] == [
        -2,
        0,
        0,
        -d + l * alpha - alpha**2 / 2 - 2 * z,
        0,
        0,
        d * (b - v * z),
    ]
    assert [sb(p0[j]) for j in (10, 9, 6, 5, 3)] == [2, 0, d, 0, d * v]
    for t in (g0[9], f0[13], f0[16], f0[11]):
        assert not deriv(t, 13)
    # In the limit the free variation y13 +=4 sends
    # (m/epsilon,beta/epsilon) to their original values minus (1,2).
    # The current h is unrestricted in both vanishing calculations.
    assert not deriv(rates[2], 13) and 4 * deriv(rates[3], 13) == -1

    def slope(k):
        return limit(
            4 * deriv(f0[k], 13)
            + u0[k].derivative(ID["m"])
            + 2 * u0[k].derivative(ID["beta"])
        )

    assert slope(11) == 4 and slope(9) == 2 * l - alpha
    # No lower free coefficient than y13 enters these four limits.
    for entry in (g0[9], f0[13], f0[16], f0[11], f0[9], residue(G2)):
        assert not any(deriv(entry, i) for i in (14, 15, 16, 17))
    print(
        "All limiting pencil coefficients checked. Slopes of A_F and M_3 are 4 and 2*l-alpha"
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    check(*get_limits())
    print("PASS")
