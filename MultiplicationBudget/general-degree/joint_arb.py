"""Independent Arb certificate for simultaneous inverse data at 44 and 56.

Run with Python and python-flint. No import from any discovery script.
"""

import ast
import json
import sys
from pathlib import Path
from typing import ClassVar

from flint import arb as B
from flint import arb_mat as Mat
from flint import arb_poly as Poly
from flint import ctx

if not __debug__:
    raise RuntimeError("enable assertions")
ctx.prec = 800
G = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent
datum = json.loads((G / "joint_fibers.json").read_text(encoding="utf-8-sig"))


def given(key):
    assert all(type(q) is int for q in datum[key])
    return [B((q, -46)) for q in datum[key]]


def rawseed(k):
    file = G / ("seven_cubic.py" if k == 7 else "eight_cubic.py")
    root = ast.parse(file.read_text(encoding="utf-8-sig"))
    seeds = [
        ast.literal_eval(t.value)
        for t in root.body
        if isinstance(t, ast.Assign)
        and any(isinstance(a, ast.Name) and a.id == "SEED" for a in t.targets)
    ]
    assert len(seeds) == 1 and len(seeds[0]) == 12 * k - 41
    return [(B(x) / 10**17).mid() for x in seeds[0]]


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


def chart(z, kind, project=None):
    Node.tape = []
    z = [Node(q) for q in z]
    X0, X1, X2, X4 = [Node(POWER[i]) for i in [0, 1, 2, 4]]
    L = X4 + z[0] * X2 + z[1] * X1
    H = Node(POWER[8]) + lin(z[2:8], [Node(POWER[i]) for i in (6, 5, 4, 3, 2, 1)])
    T = H * L
    E = [H, X4, X2, X1]
    V = [T, *E, X0]
    M = T + lin(z[8:12], E)
    extras = {"V": [f.value for f in V]}
    if kind in (7, 8, "C"):
        R = H + lin(z[12:15], E[1:])
        N = lin(z[15:19], E)
    if kind in (7, 8):
        k = z[23]
        D = lin(z[19:23], E)
        A = (M + N) * (M - N) + k * (R + D) * (R - D)
        B0 = M * R - N * D
        extras.update(A=A.value, B=B0.value)
        if kind == 7:
            result = (A + z[24] * B0 + lin(z[25:31], V)) * (
                B0 + lin(z[31:37], V)
            ) + lin(z[37:43], V)
        else:
            basis = [X1, X2, X4, H, T, B0, A]
            Z = (A + lin(z[24:30], basis[:6])) * (B0 + lin(z[30:35], basis[:5]))
            P = lin(z[35:42], basis)
            D = T + lin(z[42:46], basis[:4])
            W = lin(z[46:53], basis) + z[54] * X0
            result = (Z + P) * D + W + z[53] * Z
            extras.update(D=(D + z[53] * X0).value, Z=Z.value, P=P.value, W=W.value)
    else:
        if kind == "A":
            A = M * (X4 + z[12] * X2 + z[13] * X1)
            result = (A + lin(z[14:20], V)) * (A + lin(z[20:25], V[:-1])) + lin(
                z[25:31], V
            )
        if kind == "B":
            A = M * (H + lin(z[12:15], E[1:]))
            result = (A + lin(z[15:20], V[:-1])) * (T + lin(z[20:25], V[1:])) + lin(
                z[25:31], V
            )
        if kind == "C":
            A = (M + N) * (M - N)
            result = (A + lin(z[20:25], V[:-1])) * (R + z[19] * X0) + lin(z[25:31], V)
        extras.update(A=A.value, Z=result.value)
        if len(z) == 42:
            D = T + lin(z[31:36], V[1:])
            W = lin(z[36:42], [A, *V[1:]])
            result = result * D + W
            extras.update(D=D.value, W=W.value)
    if project == "D":
        result = D
    if isinstance(project, tuple):
        # The four multiplier values are fixed here. Their dependence on
        # the base coordinates is handled by the implicit Jacobian.
        result = result + lin([Node(q) for q in project], [A, B0, T, H])
    result.adj = one
    for item in reversed(Node.tape):
        for par, mult in item.parents:
            par.adj = par.adj + item.adj * mult
    f = result.value
    if project:
        return [w.adj for w in z]
    assert f.degree() in (32, 44, 56) and f[f.degree()] == 1 and f[f.degree() - 1] == 0
    J = Mat([[w.adj[i] for w in z] for i in range(f.degree() - 1)])
    return f, J, extras


def dot(a, V):
    return sum((v * t for t, v in zip(a, V, strict=True)), zero)


def convert(P, V):
    co = []
    for v in V:
        t = P[v.degree()]
        co.append(t)
        P = P - v * t
    assert all(q.contains(0) for q in P.coeffs())
    return co


def equal(A, B):
    assert all(c.contains(0) for c in (A - B).coeffs())


def eqchart(z, k, target):
    f, J, _ = chart(z, k)
    return Mat([[f[i] - target[i]] for i in range(len(z))]), J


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


def regular(J, tag):
    assert J.nrows() == J.ncols()
    C = J.mid().inv().mid()
    e = norm(identity(J.nrows()) - C * J)
    assert e < B((1, -60)), (tag, e)
    print(tag, "norm I-CJ < 2^" + pw(e), flush=True)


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


def diff(a, b):
    return [u - v for u, v in zip(a, b, strict=True)]


def add(a, b):
    return [u + v for u, v in zip(a, b, strict=True)]


def center(k):
    n = 12 * k - 40
    Y = X**n + X**3
    z = contract(lambda w: eqchart(w, k, Y), rawseed(k), 520, "center " + str(k))
    assert z[23] > B(1) / 8
    _, _, parts = chart(z, k)
    if k == 7:
        return z, Y, parts
    # D includes the readout coefficient on Z. The effective remainder
    # before division is W-z[53] P; both high columns matter here.
    v = parts["V"]
    D = parts["D"]
    Q = Y // D
    correction = (parts["W"] - z[53] * parts["P"]) // D
    t = convert(correction, v)
    equal(Q, parts["Z"] + parts["P"] + correction)
    u, vv = z[24:29][::-1], z[30:35][::-1]
    b = z[29]
    g = z[41]
    f = z[40] - b * g
    w = [p - f * x - g * y for p, x, y in zip(z[35:40][::-1], vv, u, strict=True)] + [
        -f * g
    ]
    z7 = z[:24] + [b] + u + [f] + vv + [g] + add(w, t)
    y, j, parts7 = chart(z7, 7)
    equal(y, Q)
    regular(j, "quotient 8 to 7")
    return z7, Q, parts7


def single_target(z, Y0, W, mode=0):
    atoms = [chart(z[42 * i : 42 * i + 42], c) for i, c in enumerate("ABC")]
    if mode:
        W = [POWER[i] for i in (5, 6, 7)]
    else:
        W = W[1:]
    target = Y0 + dot(z[126:], W)
    eq = []
    J = Mat(129, 129)
    for k, (y, m, _) in enumerate(atoms):
        for i in range(43):
            n = 43 * k + i
            eq.append([y[i] - target[i]])
            for j in range(42):
                J[n, 42 * k + j] = m[i, j]
            for j in range(3):
                J[n, 126 + j] = -W[j][i]
    return Mat(eq), J


def cols(arr, n):
    return Mat([[p[i] for p in arr] for i in range(n)])


def polys(M):
    return [Poly(v) for v in M.transpose().tolist()]


def ranks(z, Y0, Y1, box, alpha, M):
    """One nonsingular 38-by-38 minor for each pair of quotients.

    Inputs are seven-chart slots 0,...,37 with alpha fixed.
    Outputs are the 31 unshifted rows and shifted rows 4,...,10.
    The other five source columns vanish identically. The row 12 of
    the quotient difference isolates alpha when it is allowed to vary.
    """
    dy0 = chart(z, 7, "result")[:38]
    partial = chart(z, 7, tuple([alpha] + box[-3:]))[:38]
    # The same forcing occurs in each set of 43 equations.
    rhs = Mat(cols(partial, 43).tolist() * 3)
    C = M.mid().inv().mid()
    sol = (C * M).solve(C * rhs).tolist()
    for i, knd in enumerate("ABC"):
        w = box[42 * i : 42 * i + 42]
        _, J, p = chart(w, knd)
        V = Mat(sol[42 * i : 42 * (i + 1)])
        D = p["D"]
        q0, q1 = Y0 // D, Y1 // D
        # A monic centered D of degree 12 only changes at 0,...,10.
        dD = polys(cols(chart(w, knd, "D"), 11) * V)
        dy1 = polys(J * V)
        # Euclidean quotient differential, including the varying divisor.
        q0rows = cols([(f - g * q0) // D for f, g in zip(dy0, dD, strict=True)], 31)
        q1rows = cols([(f - g * q1) // D for f, g in zip(dy1, dD, strict=True)], 31)
        minor = Mat(q0rows.tolist() + q1rows.tolist()[4:11])
        regular(minor, knd + " pair 38")
        det = minor.det()
        assert abs(det) > B((1, -20))
        print(knd, "38 determinant", det.str(12))
        # The other individual quotient also has full differential.
        regular(q1rows * q1rows.transpose(), knd + " shifted rank 31")


def run(k):
    z, Y0, parts = center(k)
    W = [parts["A"], parts["B"], parts["V"][0], parts["V"][1]]
    init = given("solk" + str(k))
    alpha = init[126]
    eq = lambda w: single_target(w, Y0 + alpha * W[0], W)
    box = contract(eq, init[:126] + init[127:], 310, "joint 129 " + str(k))
    regular(single_target(box, Y0, W, 1)[1], "rows 5,6,7")
    alpha, beta, t, h = [alpha] + box[-3:]
    Y1 = Y0 + dot([alpha, beta, t, h], W)
    zz = z.copy()
    u = beta - alpha * z[24]
    zz[36] += alpha
    zz[30] += u
    zz[37:43] = add(
        diff(diff(z[37:43], [alpha * w for w in z[25:31]]), [u * w for w in z[31:37]]),
        [t, h, B(0), B(0), B(0), -alpha * u],
    )
    y1, j, _ = chart(zz, 7)
    equal(y1, Y1)
    regular(j, "shifted 7")
    divs = []
    assert not alpha.contains(0)
    for i, knd in enumerate("ABC"):
        w = box[42 * i : 42 * i + 42]
        yi, j, data = chart(w, knd)
        equal(yi, Y1)
        for omit in [5, 6, 7]:
            regular(
                Mat([r for j0, r in enumerate(j.tolist()) if j0 != omit]),
                knd + " omit " + str(omit),
            )
        regular(chart(w[:31], knd)[1], knd + " raw six")
        D = data["D"]
        assert abs(w[5] - w[2] * w[1] - w[3] * w[0] + 2 * w[0] * w[1]) > B((1, -6))
        assert all(abs(D[10] - E[10]) > B((1, -10)) for E in divs)
        divs.append(D)
        q1, q0 = Y1 // D, Y0 // D
        # Remainder W is in V², so its quotient is exactly in V.
        assert not q1[12].overlaps(q0[12])
        assert (q1[12] - q0[12]).overlaps(alpha)
        adj = convert(data["W"] // D, data["V"])
        x = w[:25] + add(w[25:31], adj)
        v1, J1, _ = chart(x, knd)
        equal(v1, q1)
        regular(J1, knd + " shifted quotient")
        x0 = contract(
            lambda z, knd=knd, q0=q0: eqchart(z, knd, q0),
            given("kalt" + str(k) + str(i)),
            150,
            knd + " base quotient",
        )
        assert abs(x0[2] - w[2]) > B((1, -20))
    ranks(z, Y0, Y1, box, alpha, eq(box)[1])
    print("PASS", k, flush=True)


if __name__ == "__main__":
    run(7)
    run(8)
