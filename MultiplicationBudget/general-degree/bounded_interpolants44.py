"""Exact polynomial identities for the bounded-interpolant argument at seven."""

from collections import defaultdict

import sympy as sp

A, B, C, mu, nu, eps, s, t, a = sp.symbols("A B C mu nu eps s t a")


def add(*terms):
    out = defaultdict(int)
    for coeff, p in terms:
        for (i, j), x in p.items():
            out[i, j] += coeff * x
    return out


def product(*terms):
    out = {(0, 0): 1}
    for p in terms:
        tmp = defaultdict(int)
        for (i, j), x in out.items():
            for (k, l), y in p.items():
                tmp[i + k, j + l] += x * y
        out = tmp
    for m in range(max(j for i, j in out), 3, -1):
        for i, j in tuple(out):
            if j == m:
                x = out.pop((i, j))
                out[i, j - 2] += A * x
                out[i, j - 3] += B * x
                out[i, j - 4] += C * x
                out[i + 1, j - 4] += mu * x
    return out


def zero(p):
    assert sp.expand(p) == 0


def symbols(tag, slots):
    return {divmod(i, 4): sp.Symbol(f"{tag}{i}") for i in slots}


def check_slots():
    H = {(2, 0): 1, **symbols("h", (6, 5, 3))}
    T = {(3, 0): 1, **symbols("t", (10, 9, 7, 6, 5, 3))}

    def arm(i):
        u, v = sp.symbols(f"u{i} v{i}")
        c = symbols(f"c{i}", (4, 2, 1))
        e = symbols(f"e{i}", (4, 2, 1))
        return add(
            (1, product(H, H)),
            (1, product(c, H)),
            (u, T),
            (v, H),
            (1, symbols(f"l{i}", (4, 2, 1, 0))),
            (eps, product(T, add((s if i == 0 else t, H), (1, e)))),
            (i * a * eps**2, product(T, T)),
        )

    R0, R1 = arm(0), arm(1)
    labels = sp.symbols("X0 m0 n0 b0 d0 g0 X1 m1 n1 b1 d1 g1")

    def interp(i):
        return dict(
            zip(
                [(2, 0), (1, 2), (1, 1), (0, 4), (0, 3), (0, 2)],
                labels[6 * i : 6 * i + 6],
                strict=True,
            )
        )

    N0, N1 = map(interp, (0, 1))
    NN = product(N0, N1)
    assert max(4 * i + j for i, j in NN) <= 16
    zero(NN[4, 0] - labels[0] * labels[6])
    Z = add((1, product(N0, R1)), (1, product(N1, R0)))
    for i in range(25, 33):
        zero(Z[divmod(i, 4)].subs(eps, 0) if Z[divmod(i, 4)] else 0)
    zero(Z[6, 0].subs(eps, 0) - labels[0] - labels[6])
    sub = {eps: 0, **{labels[k]: 0 for k in (0, 1, 2, 6, 7, 8)}}
    e0 = labels[3] + labels[9]
    for i, v in (
        (20, mu * e0),
        (19, labels[4] + labels[10]),
        (18, labels[5] + labels[11] + A * e0),
        (17, B * e0),
        (16, C * e0),
    ):
        # Higher slots from the same lower coefficient polynomial
        # enter through H^2. Subtract the triangular action first.
        lower = add((1, product(N0, H, H)), (1, product(N1, H, H)))
        margin = (Z[divmod(i, 4)] - lower[divmod(i, 4)]).subs(sub)
        zero(margin if i > 16 else margin.subs(mu, 0))
        lower0 = add((1, product(N0)), (1, product(N1)))
        zero(lower0[divmod(i - 16, 4)].subs(sub) - v)
    test = sp.expand(Z[6, 0].subs({B: 0, mu: eps * nu}))
    zero(test.coeff(eps, 0) - labels[0] - labels[6])
    zero(test.coeff(eps, 1).subs({labels[0]: 0, labels[6]: 0}))
    test = sp.expand(
        Z[5, 0].subs({B: 0, C: 0, mu: eps * nu, labels[0]: 0, labels[6]: 0})
    )
    zero(test.coeff(eps, 0))
    zero(test.coeff(eps, 1).subs({labels[k]: 0 for k in (1, 2, 7, 8)}) - nu * e0)
    print("Unreduced interpolation and slots 24, 20, 19, 18, 17, 16 checked")


def physical():
    V = sp.Symbol("V")
    p, q, r, w = sp.symbols("p q r w")
    f0 = 1 + s * V
    f1 = 1 - s * V + s**2 * V**2
    high = sp.expand(f1 * (p * V + q) + f0 * (r * V + w))
    mat = sp.Matrix([high.coeff(V, k) for k in range(4)]).jacobian([p, q, r, w])
    print("Mixed coefficient determinant", sp.factor(mat.det()))
    zero(mat.det() - 3 * s**4)
    a0, a1, b0, b1 = sp.symbols("a0 a1 b0 b1")
    N0 = a0 * V**2 + b0 * (C + nu * V)
    N1 = a1 * V**2 + b1 * (C + nu * V)
    Y = sp.expand((V**4 * f0 + N0) * (V**4 * f1 + N1))
    zero(Y.coeff(V, 4) - C * (b0 + b1) - a0 * a1)
    zero(Y.coeff(V, 3) - nu * (a0 * b1 + a1 * b0))
    zero(Y.coeff(V, 2) - nu**2 * b0 * b1 - C * (a0 * b1 + a1 * b0))
    zero(Y.coeff(V, 5) - nu * (b0 + b1) - s * C * (b1 - b0))
    print("Physical pure coefficients at 2, 3, 4, 5 checked")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    check_slots()
    physical()
