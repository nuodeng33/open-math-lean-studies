"""No contracted divisors for the degree-44 finite one-mark chart."""

from weakdiv7 import (
    X,
    comb,
    interpolate,
    nmod_mat,
    nmod_poly,
    p,
    plus,
    rows,
    target_weights,
    times,
    vectors,
)

prefix_weights = [2, 2, 3, 5]
kernel_weights = (
    [3, 4, 6, 7]
    + [4, 8, 10, 11] * 2
    + [4]
    + [12, 16, 20, 22, 23, 24]
    + [4]
    + list(range(12, 5, -1))
    + list(range(20, 13, -1))
    + [32, 36, 40, 42, 43, 44]
)
weight = sum(target_weights) - sum(kernel_weights)
assert len(kernel_weights) == len(rows) == 40 and weight == 349


def jac(z):
    d, alpha, beta, gamma = z[:4]
    x = z[4:]
    e = x[0]
    q = pow(4, -1, p)
    u = (alpha - 3 * d) * q % p
    v = (beta - 3 * e) * q % p
    h = ((gamma + 3 * d * e) * q + u * v) % p
    H = [0, x[3], x[2], h, x[1], v, u, 0, 1]
    L = [0, e, d, 0, 1]
    T = times(H, L)
    H2 = times(H, H)
    W = [H, X(4), X(2), X(1)]
    V = [T, *W, X(0)]

    def lin(a, b):
        return comb(*list(zip(a, b, strict=True)))

    A = plus(T, lin(x[4:8], W))
    B = plus(T, lin(x[8:12], W))
    G = plus(times(H2, plus(L, [x[19]])), times(H, x[20:27]), x[27:34])
    F = comb((1, times(A, B)), (x[12], G), (1, lin(x[13:19], V)))
    C = comb((1, F), (x[12], G))
    DG = comb((2, times(H, plus(L, [x[19]]))), (1, x[20:27]))
    DF = comb(
        (1, times(plus(L, [x[4]]), B)),
        (1, times(plus(L, [x[8]]), A)),
        (x[13], L),
        (x[14], [1]),
    )
    JH = comb((1, times(DF, G)), (1, times(DG, C)), (x[34], L), (x[35], [1]))
    JL = comb(
        (1, times(times(H, plus(A, B, [x[13]])), G)), (1, times(H2, C)), (x[34], H)
    )
    He = comb((-3 * q, X(5)), (3 * q * (d - u), X(3)))
    de = plus([0] + JL, times(He, JH))

    def shifts(a, indices):
        return [[0] * i + a for i in indices]

    cols = [de] + shifts(JH, (4, 2, 1))
    cols += [times(times(B, G), a) for a in W] + [times(times(A, G), a) for a in W]
    cols += [times(G, G)] + [times(G, a) for a in V]
    cols += [times(H2, C)] + shifts(times(H, C), range(7)) + shifts(C, range(7)) + V
    assert len(cols) == 40 and all(
        all(c[j] == 0 for j in range(len(c)) if j == 39 or j > 40) for c in cols
    )
    return nmod_mat(40, 40, [c[i] if i < len(c) else 0 for c in cols for i in rows], p)


def sample(z, inds):
    A = jac(z)
    d = int(A.det())
    if not d:
        return None
    adj = A.inv() * d
    out = [d]
    for k in inds:
        v = [0] * 4 + list(map(int, adj.tolist()[k]))
        vals = []
        for s in (-3, -2, -1, 1, 2, 3):
            dA = jac([(a + s * b) % p for a, b in zip(z, v, strict=True)])
            C = adj * dA
            vals.append(sum(int(C[i, i]) for i in range(40)) % p)
        g = (
            sum(a * b for a, b in zip(vals, [-1, 9, -45, 45, -9, 1], strict=True))
            * pow(60, -1, p)
            % p
        )
        out.append(g)
    return out


def demo(seed=13, inds=(36,)):
    a, b = [v[:44] for v in vectors(seed)]
    weights = prefix_weights + kernel_weights
    m = 2 * weight - min(target_weights[j] for j in inds)
    xs = []
    samples = []
    for t in range(m + 32):
        z = [(u + v * pow(t, w, p)) % p for u, v, w in zip(a, b, weights, strict=True)]
        s = sample(z, inds)
        if s:
            xs.append(t)
            samples.append(s)
            if len(xs) >= m + 4:
                break
    assert len(xs) >= m + 1
    polys = [interpolate(xs, Y) for Y in zip(*samples, strict=True)]
    J = polys[0]
    D = J
    print("J weight", weight, "degree", J.degree(), "J(b)", jac(b).det())
    assert J.degree() == weight and int(J.leading_coefficient()) == int(jac(b).det())
    for k, O in zip(inds, polys[1:], strict=True):
        print(
            "probe",
            k,
            "output",
            rows[k],
            "degree",
            O.degree(),
            "bound",
            2 * weight - target_weights[k],
        )
        assert O.degree() <= 2 * weight - target_weights[k]
        D = D.gcd(O)
    print(
        "gcd degree",
        D.degree(),
        "factor degrees",
        [(q.degree(), j) for q, j in D.factor()[1]],
    )
    f = [
        nmod_poly([u] + [0] * (w - 1) + [v], p)
        for u, v, w in zip(a, b, weights, strict=True)
    ]
    d, alpha, beta, gamma, e = f[:5]
    q = pow(4, -1, p)
    u = (alpha - 3 * d) * q
    v = (beta - 3 * e) * q
    h = (gamma + 3 * d * e) * q + u * v - u * e - v * d + 2 * d * e
    print("h gcd", h.gcd(D).degree(), "repeated", J.gcd(J.derivative()).degree())
    if D.degree() <= 40:
        print("D", D)
    assert D.is_one()
    return J, D, h


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    from fractions import Fraction
    from math import prod

    print("weighted Bezout bound", Fraction(prod(target_weights), prod(kernel_weights)))
    demo()
    print("PASS")
