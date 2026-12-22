"""Boundary maps for bounded readout of the two coordinate axes in B."""

from math import comb

from flint import nmod_mat, nmod_poly

P = 65537


def mon(d):
    return nmod_poly([0] * d + [1], P)


one = mon(0)
X = mon(1)
S = mon(2)


def row(code, values):
    data = iter(values)
    keys = []

    def draw(name):
        keys.append(name)
        return next(data)

    def take(names):
        return [draw(t) for t in names.split()]

    first = code.startswith("X")
    high = code in ("X3", "Y4", "Y5")
    rank = code in ("X1", "Y2", "Y3")
    u, v, d, e, A, B = take("u v d e A B")
    U = u - 2 * d
    V = v - 2 * e
    h = draw("h") if rank else 0
    z = h + u * e + v * d - 2 * d * e
    H = mon(8) + u * mon(6) + v * mon(5) + z * mon(3)
    L = mon(4) + d * S + e * X
    if not high:
        s = draw("s")
    if code == "X1":
        x = y = 0
    elif code in ("Y2", "Y3"):
        x = 0
        y = draw("y")
    elif code == "X3":
        nu = draw("nu")
        x = nu * U
        y = nu * V
    else:
        x, y = take("x y")
    if high:
        C = 0
        cs = draw("cs")
        hs = {"X3": -2 * V * x, "Y4": -U * y - V * x, "Y5": 0}[code]
    else:
        hs = s * h
        if rank:
            C = -hs - (U * y if code == "Y3" else 0)
        else:
            C = draw("C")
        cs = C * s
    T = H * L + A * L * S + B * L * X + C * mon(3)
    pp, w4, w2, w1, w0, f4, f2, f1 = take("p0 w4 w2 w1 w0 f4 f2 f1")
    base = (
        H**2 * (L + pp)
        + H
        * (
            (2 * A + x) * L * S
            + (2 * B + y) * L * X
            + (C - hs) * mon(3)
            + w4 * L
            + w2 * S
            + w1 * X
            + w0
        )
        + (cs + A * (y + B) + B * (x + A)) * L * mon(3)
        + f4 * L
        + f2 * S
        + f1 * X
    )
    if high or rank:
        f6, f5, f3 = take("f6 f5 f3")
    else:
        p = pp - s
        c = U * s + x + A
        j = V * s + y + B
        r = d * (U + d)
        t = e * (V + e) - d * r
        n = -e * r
        q = draw("q")
        l = w2 - p * c - s * (t + A)
        m = w1 - p * j - s * (n + B)
        w = w4 - p * s - s * r
        Z = C * c - s * A * h
        f6 = B * (y + B) + s * r * A + s * l + A * w - A * (A + x) * (U + d) + x * q
        f5 = s * r * B + Z + s * m + B * w - A * (A + x) * (V + e) + y * q
        f3 = (
            s * (t * B + n * A)
            - d * Z
            + l * j
            + m * c
            + C * w
            - h * A * (A + x)
            - (s * h + C) * q
        )
        if not first:
            a0 = draw("a0")
            f5 -= a0 * C
            f3 -= a0 * U * C
    F = base + f6 * L * S + f5 * L * X + f3 * mon(3)

    def form(tag, basis):
        return sum(draw(tag + str(i)) * p for i, p in enumerate(basis))

    G = T + form("g", [H, L, S, X, one])
    if first:
        G += draw("b") * L * X
    W = form("wread", [T, H, L, S, X, one])
    assert len(set(keys)) == len(keys) == 31, (code, keys)
    Y = F * G + W
    assert Y.degree() == 32 and Y[32] == 1 and not Y[31]
    return Y, keys


def det(code, seed=427, degree=14):
    vals = []
    for _ in range(31):
        seed = seed * 48271 % 2147483647
        vals.append(seed % P)
    z, _ = row(code, vals)
    co = [
        (-1) ** (i + 1) * comb(degree, i) * pow(i, -1, P) % P
        for i in range(1, degree + 1)
    ]
    cols = []
    for i in range(31):
        col = sum(
            w * (row(code, vals[:i] + [vals[i] + j] + vals[i + 1 :])[0] - z)
            for j, w in enumerate(co, 1)
        )
        assert col.degree() <= 30
        cols.append([int(col[k]) for k in range(31)])
    D = nmod_mat(cols, P)
    print(code, D.rank(), D.det())
    return D.det()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for c in ("X1", "X2", "X3", "Y1", "Y2", "Y3", "Y4", "Y5"):
        assert det(c)
    print("PASS")
