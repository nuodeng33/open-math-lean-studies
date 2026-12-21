"""Independent interval checks, forward differentiation over R[X].
Requires python-flint. Seeds are read from common_fiber.json.
"""

import json
from pathlib import Path

from flint import arb as B
from flint import arb_mat as Mat
from flint import arb_poly as Poly
from flint import ctx

if not __debug__:
    raise RuntimeError("Do not disable asserts")
ctx.prec = 640
names = "ABC"
slots = [5, 6, 7, 9, 10, 11]
piv = [5, 7, 9]
free = [3, 6, 8, 10, 11]
seed_data = json.loads(
    Path(__file__).with_name("common_fiber.json").read_text(encoding="utf-8-sig")
)
assert seed_data["rows"] == slots
seeds = {"joint": seed_data["direct"], "seven": seed_data["seven"]}
assert len(seeds["joint"]) == 132 and len(seeds["seven"]) == 43
zseed = [B((q, -46)) for q in seeds["joint"]]
sseed = [B((q, -46)) for q in seeds["seven"]]
sseed[23] = sseed[23].sqrt()


def two(n):
    return B((1, n))


zero = Poly([])
unit = Poly([1])


class Dual:
    def __init__(self, v, d=None):
        self.v = v if isinstance(v, Poly) else Poly([v])
        self.d = d or {}

    def __add__(a, b):
        return Dual(
            a.v + b.v,
            {j: a.d.get(j, zero) + b.d.get(j, zero) for j in a.d.keys() | b.d.keys()},
        )

    def __sub__(a, b):
        return Dual(
            a.v - b.v,
            {j: a.d.get(j, zero) - b.d.get(j, zero) for j in a.d.keys() | b.d.keys()},
        )

    def __mul__(a, b):
        return Dual(
            a.v * b.v,
            {
                j: a.d.get(j, zero) * b.v + b.d.get(j, zero) * a.v
                for j in a.d.keys() | b.d.keys()
            },
        )


def power(i):
    return Dual(Poly([0] * i + [1]))


def lin(c, v):
    assert len(c) == len(v)
    return sum((x * y for x, y in zip(c, v)), Dual(0))


def differential(F, rows, cols):
    return Mat([[F.d.get(j, zero)[i] for j in range(cols)] for i in range(rows)])


def chart(xx, chart_name):
    z = [Dual(a, {i: unit}) for i, a in enumerate(xx)]
    x, s, q = map(power, [1, 2, 4])
    L = q + z[0] * s + z[1] * x
    H = power(8) + lin(z[2:8], list(map(power, [6, 5, 4, 3, 2, 1])))
    T = H * L
    E = [H, q, s, x]
    V = [T, *E, Dual(1)]
    M = T + lin(z[8:12], E)
    if chart_name == "A":
        P = M * (q + z[12] * s + z[13] * x)
        Z = (P + lin(z[14:20], V)) * (P + lin(z[20:25], V[:-1])) + lin(z[25:31], V)
    elif chart_name == "B":
        P = M * (H + lin(z[12:15], E[1:]))
        Z = (P + lin(z[15:20], V[:-1])) * (T + lin(z[20:25], V[1:])) + lin(z[25:31], V)
    else:
        R = H + lin(z[12:15], E[1:])
        N = lin(z[15:19], E)
        if chart_name == "7":
            K = lin(z[19:23], E)
            t = z[23]
            a = xx[23]
            assert a > 0
            recip = Dual(1 / (4 * a), {23: Poly([-1 / (4 * a * a)])})
            plus = (M + N + t * (R + K)) * (M - N + t * (R - K))
            minus = (M + N - t * (R + K)) * (M - N - t * (R - K))
            A = (plus + minus) * Dual(B((1, -1)))
            G = (plus - minus) * recip
            # Verify cancellation at the level of values and first derivatives.
            check = G - (M * R - N * K)
            for u in [check.v] + list(check.d.values()):
                assert all(v.contains(0) for v in u)
            Y = (A + z[24] * G + lin(z[25:31], V)) * (G + lin(z[31:37], V)) + lin(
                z[37:43], V
            )
            assert Y.v[44].contains(1) and Y.v[43].contains(0)
            assert all(Y.v[i].contains(0) for i in range(45, len(Y.v)))
            return Y
        assert chart_name == "C"
        P = (M + N) * (M - N)
        Z = (P + lin(z[20:25], V[:-1])) * (R + z[19]) + lin(z[25:31], V)
    if len(z) == 31:
        return Z
    D = T + lin(z[31:36], V[1:])
    W = lin(z[36:42], [P] + V[1:])
    Y = Z * D + W
    assert Y.v.degree() == 44 and Y.v[44] == 1 and Y.v[43] == 0
    return Y, D, W, Z, P, V


def norm(A):
    return max(sum((c.abs_upper() for c in row), B(0)).upper() for row in A.tolist())


def ident(n):
    return Mat([[int(i == j) for j in range(n)] for i in range(n)])


def report(u, n, tag):
    assert u < two(n), (u, n, tag)
    while n > -1000 and u < two(n - 1):
        n -= 1
    print(tag, "< 2^" + str(n))


def invert(J, name):
    A = J.mid().inv().mid()
    report(norm(ident(J.nrows()) - A * J), -60, name + " inverse defect")
    return A


def certify(f, x, bits, label):
    x = [q.mid() for q in x]
    for i in range(9):
        v, J = f(x)
        step = J.mid().solve(v.mid())
        x = [(q - step[j, 0]).mid() for j, q in enumerate(x)]
        if norm(step) < two(-bits - 50):
            break
    print(label, i + 1, "Newton steps, radius 2^-" + str(bits))
    box = [q + B(0, (1, -bits)) for q in x]
    v, J = f(x)
    A = J.mid().inv().mid()
    rho = norm(ident(len(x)) - A * f(box)[1])
    err = norm(A * v)
    report(rho, -20, label + " derivative bound")
    report(err, -bits - 20, label + " displacement bound")
    return box


def diag(mats, extra):
    k = len(mats)
    a = Mat(43 * k, 42 * k + extra)
    for d, J in enumerate(mats):
        for i in range(43):
            for j in range(42):
                a[d * 43 + i, d * 42 + j] = J[i, j]
    return a


def split(x):
    return [x[42 * i : 42 * (i + 1)] for i in range(3)]


def target(x):
    z = power(44).v + power(3).v
    for j, l in enumerate(slots):
        a = x[126 + piv.index(l)] if l in piv else zseed[126 + j]
        z += power(l).v * a
    return z


def joint(x):
    yy = target(x)
    y = [chart(z, c)[0] for z, c in zip(split(x), names)]
    b = Mat([[(f.v - yy)[i]] for f in y for i in range(43)])
    a = diag([differential(f, 43, 42) for f in y], 3)
    for k in range(3):
        for j, l in enumerate(piv):
            a[k * 43 + l, 126 + j] = -1
    return b, a


x = certify(
    joint, zseed[:126] + [zseed[126 + slots.index(l)] for l in piv], 280, "joint"
)
Ystar = target(x)
print("approximate [5,6,7,9,10,11] of target", [float(Ystar[l]) for l in slots])


def seven(z):
    y = chart(z, "7")
    return Mat([[(y.v - Ystar)[i]] for i in range(43)]), differential(y, 43, 43)


s = certify(seven, sseed, 150, "seven")
assert s[23] > 1 and s[23] < 2
invert(seven(s)[1], "upper")
print("regular polar root, 1 < t < 2")

data = [chart(z, c) for z, c in zip(split(x), names)]
J = [differential(u[0], 43, 42) for u in data]
# Independently compute the implicit differential by interval solve.
J129 = joint(x)[1]
rhs = Mat([[int(i % 43 == l) for l in free] for i in range(129)])
delta = J129.solve(rhs)
for i, (z, c, (Y, D, W, Z, P, V)) in enumerate(zip(split(x), names, data)):
    div = D.v
    H = V[1].v
    h = H[3] - H[6] * z[1] - H[5] * z[0] + 2 * z[0] * z[1]
    assert not h.contains(0)
    for k in range(i):
        assert not (div[10] - data[k][1].v[10]).contains(0)
    print(c, "h, D10 (approx)", float(h), float(div[10]))
    invert(differential(Z, 31, 31), c + " raw 6")
    adj = W.v // div
    shifted = z[:31]
    for j, (v, l) in enumerate(zip(V, [12, 8, 4, 2, 1, 0])):
        coeff = adj[l]
        shifted[j + 25] += coeff
        adj -= v.v * coeff
    assert all(q.contains(0) for q in adj)
    lower = chart(shifted, c)
    assert all(q.contains(0) for q in lower.v - (power(44).v // div))
    invert(differential(lower, 31, 31), c + " quotient 6")
    r = P.v - div * (P.v // div)
    L = diag([J[l] for l in range(3) if l != i], 2)
    for k in range(2):
        for l in range(12):
            L[k * 43 + l, 84] = H[l]
            L[k * 43 + l, 85] = r[l]
    invert(L, c + " other two normals")
    di = differential(D, 11, 42) * Mat(delta.tolist()[42 * i : 42 * (i + 1)])
    block = Mat(di.tolist()[:5])
    assert not block.det().contains(0)
    print(c, "rank-five divisor minor at rows 0 through 4")
    invert(block, c + " divisor minor")
print("All checks passed")
