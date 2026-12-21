"""Independent four-center verifier over real balls.
Input: shared_orbits.json as first argument or alongside this file.
"""

import json
import sys
from pathlib import Path

from flint import arb as B
from flint import arb_mat as Mat
from flint import arb_poly as Poly
from flint import ctx

if not __debug__:
    raise RuntimeError("Do not disable asserts")
ctx.prec = 640
path = (
    Path(sys.argv[1])
    if len(sys.argv) > 1
    else Path(__file__).with_name("shared_orbits.json")
)
seeds = json.loads(path.read_text(encoding="utf-8-sig"))
assert set(seeds) == {"32-geom7", "44-geom7", "44-p47", "56-p47"}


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


def chart(xx):
    z = [Dual(a, {i: unit}) for i, a in enumerate(xx)]
    x, s, q = map(power, [1, 2, 4])
    L = q + z[0] * s + z[1] * x
    H = power(8) + lin(z[2:8], list(map(power, [6, 5, 4, 3, 2, 1])))
    T = H * L
    E = [H, q, s, x]
    V = [T, *E, Dual(1)]
    M = T + lin(z[8:12], E)
    R = H + lin(z[12:15], E[1:])
    N = lin(z[15:19], E)
    if len(z) == 31:
        P = (M + N) * (M - N)
        return (P + lin(z[20:25], V[:-1])) * (R + z[19]) + lin(z[25:31], V)
    K = lin(z[19:23], E)
    t = z[23]
    a = xx[23]
    assert a > 0
    recip = Dual(1 / (4 * a), {23: Poly([-1 / (4 * a * a)])})
    plus = (M + N + t * (R + K)) * (M - N + t * (R - K))
    minus = (M + N - t * (R + K)) * (M - N - t * (R - K))
    A = (plus + minus) * Dual(B((1, -1)))
    G = (plus - minus) * recip
    # Formal cancellation in the two true product directions.
    check = G - (M * R - N * K)
    for u in [check.v] + list(check.d.values()):
        assert all(v.contains(0) for v in u)
    if len(z) == 43:
        return (A + z[24] * G + lin(z[25:31], V)) * (G + lin(z[31:37], V)) + lin(
            z[37:43], V
        )
    assert len(z) == 55
    U = [x, s, q, H, T, G, A]
    Z = (A + lin(z[24:30], U[:6])) * (G + lin(z[30:35], U[:5]))
    return (Z + lin(z[35:42], U)) * (T + lin(z[42:46], U[:4])) + lin(
        z[46:55], U + [Z, Dual(1)]
    )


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


def center(key, n):
    if key.endswith("p47"):
        return power(n).v + power(n - 4).v + power(n - 7).v
    assert key.endswith("geom7")
    # Coefficients of 1/(1+z^4+z^7) in ascending order of drop.
    h = [1]
    for j in range(1, n + 1):
        h.append(-sum(h[j - l] for l in [4, 7] if j >= l))
    P = Poly(h[::-1])
    assert (P - power(n + 7).v // (power(7).v + power(3).v + unit)).degree() < 0
    return P


for key, w in seeds.items():
    n = int(key.split("-")[0])
    assert len(w) == n - 1
    target = center(key, n)

    def fj(x, n=n, target=target):
        out = chart(x)
        assert out.v[n].contains(1) and out.v[n - 1].contains(0)
        assert all(out.v[j].contains(0) for j in range(n + 1, len(out.v)))
        return Mat([[(out.v - target)[j]] for j in range(n - 1)]), differential(
            out, n - 1, n - 1
        )

    seed = [B((v, -46)) for v in w]
    if n > 32:
        seed[23] = seed[23].sqrt()
    box = certify(fj, seed, 220, key)
    if n > 32:
        t = box[23]
        k = t * t
        e = -20
        assert k > two(e)
        while k > two(e + 1):
            e += 1
        print(key, "squared spacing > 2^" + str(e))
    invert(fj(box)[1], key)
print("All four real regularity checks passed.")
