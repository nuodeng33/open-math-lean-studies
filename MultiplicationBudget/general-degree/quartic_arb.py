"""Full 55-variable Arb contraction for X^56 +/- X^4 in history 55."""

import json
from pathlib import Path
from typing import ClassVar

from flint import arb as B
from flint import arb_mat as Mat
from flint import arb_poly as Poly
from flint import ctx

if not __debug__:
    raise RuntimeError("enable assertions")
ctx.prec = 384
X = Poly([0, 1])
one = Poly([1])
zero = Poly([])
POWER = [X**i for i in range(57)]


class Node:
    # Formal adjoints in the polynomial ring. One reverse pass gives the
    # full coefficient Jacobian, since each leaf is a scalar coefficient.
    tape: ClassVar[list] = []

    def __init__(self, v, parents=()):
        self.value = v if isinstance(v, Poly) else Poly([v])
        self.parents = parents
        self.adj = zero
        self.tape.append(self)

    def __add__(x, y):
        return Node(x.value + y.value, ((x, one), (y, one)))

    def __sub__(x, y):
        return Node(x.value - y.value, ((x, one), (y, -one)))

    def __mul__(x, y):
        return Node(x.value * y.value, ((x, y.value), (y, x.value)))


def lin(z, V):
    return sum((t * f for t, f in zip(z, V, strict=True)), Node(zero))


def full(z, sign):
    Node.tape = []
    z = [Node(q) for q in z]
    X0, X1, X2, X3, X4, X5, X6, X7 = [Node(POWER[i]) for i in range(8)]
    t, a, b, c, d, w, l, n2, n1, r, h2, h1 = z[:12]
    Q = X4 + t * X3
    A = X6 + a * X5 + b * X3
    T = X7 + c * X5 + d * X3
    V = [T, A, Q, X2, X1]
    E = T + r * Q + h2 * X2 + h1 * X1
    F = w * A + l * Q + n2 * X2 + n1 * X1
    H = (E * E - F * F) + lin(z[12:17], V)
    N = lin(z[17:22], V)
    R = T + lin(z[22:26], V[1:])
    L = lin(z[26:31], V)
    k, e, q = z[31:34]
    D = H - Node(B(1) / 2) * e * R
    P = D * D - N * N + k * (R * R - L * L)
    U = D * R - N * L
    W = [H, *V, X0]
    J = q * U + lin(z[34:41], W)
    M = P + e * U + lin(z[41:48], W)
    result = (M + J) * (M - J) + lin(z[48:55], W)
    result.adj = one
    for item in reversed(Node.tape):
        for par, mult in item.parents:
            par.adj = par.adj + item.adj * mult
    f = result.value
    assert f.degree() == 56 and f[56] == 1 and f[55] == 0
    return Mat([[f[i] - int(i == 4) * sign] for i in range(55)]), Mat(
        [[u.adj[i] for u in z] for i in range(55)]
    )


def identity(n):
    return Mat([[int(i == j) for j in range(n)] for i in range(n)])


def norm(a):
    return max(sum((x.abs_upper() for x in row), B(0)).upper() for row in a.tolist())


def pw(x):
    if x == 0:
        return "-infinity"
    m = 0
    assert x > 0 and x < 1
    while x < B((1, m - 1)):
        m -= 1
    return str(m)


def contract(func, guess, bits, tag):
    z = [q.mid() for q in guess]
    # Only final strict inequalities certify roots, not these proposals.
    for _ in range(8):
        y, J = func(z)
        step = J.mid().solve(y.mid())
        z = [(q - step[i, 0]).mid() for i, q in enumerate(z)]
        if norm(step) < B((1, -bits - 28)):
            break
    box = [q + B(0, (1, -bits)) for q in z]
    y, J = func(z)
    C = J.mid().inv().mid()
    rho = norm(identity(len(z)) - C * func(box)[1])
    err = norm(C * y)
    print(
        tag,
        "radius 2^",
        -bits,
        " ||Cf||<2^",
        pw(err),
        " ||I-CJ||<2^",
        pw(rho),
        flush=True,
    )
    assert rho < B((1, -20)) and err < B((1, -bits - 20)), (tag, err, rho)
    return box


if __name__ == "__main__":
    data = json.loads(
        Path(__file__).with_name("quartic55.json").read_text(encoding="utf-8-sig")
    )
    for key, sign in [("positive", 1), ("negative", -1)]:
        assert len(data[key]) == 55 and all(type(x) is int for x in data[key])
        z = [B((x, -46)) for x in data[key]]
        box = contract(lambda x, target_sign=sign: full(x, target_sign), z, 100, key)
        assert box[31] > 0 and sign * box[0] > 0
    print("PASS")
