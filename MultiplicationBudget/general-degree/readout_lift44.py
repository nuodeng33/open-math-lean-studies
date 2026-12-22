"""A direct two-scale calculation over the four-component algebra at degree 44."""

from flint import fmpq_mpoly_ctx as Ring
from flint import fmpq_poly as Poly

R = Ring.get(["l", "m", "u", "v", "h", "D", "E", "M", "t1", "t2"])
l, m, u, v, h, D, E, M, t1, t2 = R.gens()
zero, one = R.constant(0), R.constant(1)
X = Poly([0, 1])


def add(*pairs):
    o = {}
    for c, a in pairs:
        for key, p in a.items():
            o[key] = o.get(key, zero) + c * p
    return {k: v for k, v in o.items() if v}


def mul(a, b):
    o = {}
    for (i, j, k), r in a.items():
        for (s, t, u), p in b.items():
            if i + s <= 1 and j + t <= 1:
                key = (i + s, j + t, k + u)
                o[key] = o.get(key, zero) + r * p
    return {k: v for k, v in o.items() if v}


def power(a, n):
    v = {(0, 0, 0): one}
    for _ in range(n):
        v = mul(v, a)
    return v


def solve(left, right, Y, S, T, bounds):
    nr, ns = bounds
    gcd, linL, linR = left.xgcd(right)
    assert gcd == 1
    length = (left.degree(), right.degree())
    splits = []
    for k in range(sum(length)):
        f = X**k * linR % left
        g = X**k * linL % right
        assert f * right + g * left == X**k
        splits.append((f, g))
    target = {}

    def data(order, flag, sg, p):
        for (i, j, k), q in p.items():
            key = order - k, flag
            if key[0] <= nr and key[1] <= ns:
                target[key] = add((1, target.get(key, {})), (sg, {(i, j, k): q}))

    data(44, 0, 1, Y)
    if T:
        data(8, 0, 1, S)
        data(12, 1, 1, T)
    else:
        data(12, 0, -1, S)

    def pol(p):
        return {(0, 0, k): q * one for k, q in enumerate(p.coeffs()) if q}

    A, B = {(0, 0): pol(left)}, {(0, 0): pol(right)}
    assert target[0, 0] == mul(A[0, 0], B[0, 0])
    for r in range(nr + 1):
        for s in range(ns + 1):
            if not r + s:
                continue
            rhs = target.get((r, s), {})
            for (p, t), entry in A.items():
                if 0 < p + t and p <= r and t <= s and p + t < r + s:
                    rhs = add((1, rhs), (-1, mul(entry, B[r - p, s - t])))
            U, V = {}, {}
            for (i, j, k), q in rhs.items():
                for d, p in zip((U, V), splits[k], strict=True):
                    for x, c in enumerate(p.coeffs()):
                        if c:
                            d[i, j, x] = d.get((i, j, x), zero) + c * q
            assert add((1, mul(A[0, 0], V)), (1, mul(B[0, 0], U))) == rhs
            A[r, s] = U
            B[r, s] = V
            for arc, deg in zip((U, V), length, strict=True):
                for (i, j, k), coeff in arc.items():
                    if coeff:
                        assert (r + k - 4 * s - deg) % (12 if T else 16) == 0
                        assert (r - 2 * i - 3 * j) % 4 == 0
    return A


L = {(0, 0, 4): one, (1, 0, 2): l, (0, 1, 1): m}
omega = {(1, 0, 2): u, (0, 1, 1): v}
theta = {(1, 0, 2): t1, (0, 1, 1): t2}
Z = add((1, L), (one / 2, omega))
H = add((1, power(L, 2)), (1, mul(L, omega)), (h, {(1, 1, 3): one}))
T = mul(H, L)
S = add((1, H), (D, L), (D, theta), (M, {(0, 0, 0): one}))
Y = mul(power(H, 4), power(L, 3))


def octic():
    F = solve(X**24 - X**12 + 1, X**20 + X**8, Y, S, T, (15, 3))
    for k, i, j, A, B, C in [(2, 1, 0, l, u, t1), (3, 0, 1, m, v, t2)]:

        def pair(r, s, d=0, i=i, j=j, k=k):
            return F[r, s].get((i, j, 24 - k - d), zero)

        def changed(r, s, A=A, B=B, k=k, pair=pair):
            return pair(r, s, 4) - (5 * A + 2 * B) * F[r - k, s].get((0, 0, 20), zero)

        assert pair(k, 0) == 6 * A + 2 * B
        assert (
            pair(k + 12, 0) == D**3 * (28 * B - 42 * C) / 81 - 4 * D * M * (B - C) / 9
        )
        assert pair(k + 4, 1) == -2 * D * (B - C) / 3
        assert pair(k, 3) == 5 * B / 81
        assert changed(k + 4, 0) == 2 * D * (B - C) / 3
        assert changed(k, 2) == -B / 9
        assert F[k, 1].get((i, j, 4 - k), zero) == 2 * A / 3
        assert F[0, 1].get((0, 0, 4), zero) == 2 * one / 3
    print(
        "Octic first. Direct high rows 22,21,18,17 and the quartic conormal term checked."
    )


def twelve():
    H2 = power(Z, 2)
    S2 = add((1, mul(H2, L)), (D, H2), (E, Z))
    G = solve(
        X**16 + 1, X**28 - X**12, mul(power(H2, 4), power(L, 3)), S2, None, (16, 0)
    )
    b = l + u / 2
    c = m + v / 2
    assert G[2, 0].get((1, 0, 14), zero) == 4 * l + 3 * u / 2
    assert G[3, 0].get((0, 1, 13), zero) == 4 * m + 3 * v / 2

    def slot(i, j, k):
        return G[16 - k, 0].get((i, j, k), zero)

    res = (
        slot(1, 1, 3)
        - b * slot(0, 1, 5)
        - c * slot(1, 0, 6)
        + 2 * b * c * slot(0, 0, 8)
    )
    assert res == 3 * u * v * D**2 / 16
    print(
        "Twelve first. Direct quartic log drops and the residue 3*u*v*D^2/16 checked."
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    octic()
    twelve()
    print("PASS")
