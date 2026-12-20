"""C-COMPACT.md. Exact boundary jets and the two scalar resultants."""

from flint import fmpq as Q
from flint import fmpq_mpoly_ctx

from c_residue import add, coeff, divide, leading, prod, root, scale

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def high():
    names = ["r", "s", "d", "c", "K", "A", "B", "k", "l", "h", "a", "H4", "H2", "H1"]
    low = [*range(23), 24]
    ring = fmpq_mpoly_ctx.get(names + ["delta" + str(j) for j in low], "lex")
    r, s, d, c, K, A, B, k, l, h, a, H4, H2, H1, *y = ring.gens()
    one = ring.constant(1)
    u, v = 2 * k - A, 2 * l - B
    L = {4: one, 2: k, 1: l}
    Z = {4: one, 2: A - k, 1: B - l}
    H = {8: one, 6: A, 5: B, 4: H4, 3: h + A * l + B * k - 2 * k * l, 2: H2, 1: H1}
    D = add(H, scale(d, Z), {2: r, 1: s, 0: c})
    Y = add(prod(H, H, H, add(L, {0: a}), add(L, {0: a})), dict(zip(low, y)))
    YD, I = divide(Y, D)
    T = root(add(YD, scale(K, prod(D, D))), -5)
    G = coeff(T, L, -1)
    M = {j: T[j] for j in range(13)}
    S = {2: -T[-2], 1: -T[-3]}

    def pi(pol):
        return [pol[j] - D[j] * pol[8] for j in (6, 5, 3)]

    p = pi(prod(L, L))
    q = pi(scale(2, add(prod(L, S), scale(-K, M), scale(K, prod(D, L)))))
    base = add(YD, scale(-1, prod(M, M)), scale(K, prod(D, D)), scale(2, prod(D, S)))
    z = pi(add(prod(S, S), scale(K, base)))
    assert p[:2] == [u, v]
    uniform = (1, 1, 1, 2, 2)
    assert leading(G, uniform, 3) == Q(-15, 8) * r * s * d + Q(5, 8) * h * d**3 + Q(
        3, 4
    ) * c * (u * s + v * r - h * d)
    assert G.derivative(4) == -h * a * Q(1, 2)
    assert leading(G, (1, 3, 0, 3, 3), 6) == Q(3, 8) * s * s * v + Q(3, 4) * u * s * c
    for i, (n, w) in enumerate([(r, u), (s, v)]):
        a1 = leading(q[i], uniform, 3)
        a2 = leading(z[i], uniform, 6)
        assert a1.subs({2: 0, 3: 0}) == K * n / 2
        assert a2.subs({2: 0, 3: 0}) == w * K**3 / 4
        axis = (3, 1, 2, 4, 4) if i == 0 else (1, 3, 2, 4, 4)
        a3 = leading(q[i], axis, 7)
        a4 = leading(z[i], axis, 13)
        a5 = leading(q[1 - i], axis, 6)
        a6 = leading(z[1 - i], axis, 12)
        assert a3.subs({2: 0, 3: 0}) == K * n / 2
        assert a4.subs({2: 0, 3: 0}) == (-5 * K * r**3 / 8 if i == 0 else 0)
        assert a5.subs({2: 0, 3: 0}) == (
            3 * (B - l) * r**2 / 4 if i == 0 else -3 * s**2 / 4
        )
        assert a6.subs({2: 0, 3: 0}) == p[1 - i] * K**3 / 4

    # Partial derivatives in the original octic parameters.
    def phi(i):
        return divide(prod(I, {j: p.derivative(i) for j, p in D.items()}), D, -1)[0][-1]

    assert phi(3) == I[7]
    assert leading(phi(2), (1, 3, 0, 3), 12) == 4 * s**3 * c
    leading(phi(0), (1, 3, 0, 3), 10)
    pol = leading(phi(3), (1, 3, 0, 3), 9)
    assert pol.derivative(2) == 4 * s**3
    assert leading(phi(3), (1, 3, 2, 3), 11) == 4 * s**3 * d + 5 * u * s * d**4
    print("Balanced and both axis jets OK")


def oblique():
    ring = fmpq_mpoly_ctx.get(["w", "z", "b"], "lex")
    w, z, b = ring.gens()
    p = -2 + 5 * z - z**3
    a = (
        (b - w) * z**3
        + 2 * b * z**2
        + (5 * w - 7 * b - 2) * z
        + (17 * b + 6) / 7
        - 2 * w
    )
    j = -3 + 10 * z - 6 * z**2
    # x=X/(15b).
    X = 5 * b - 12 * z * (w - b)
    zrow = 15 * b * a.derivative(1) + b * X * j.derivative(1)
    drow = 7 * 15 * b * a + 5 * b * X * j
    sym = 15 * b * w**2 - 2 * b * (15 * b - X)
    radial = w * drow + 2 * b * X * p
    g1, g2, g3 = [zrow.resultant(f, 0) for f in (drow, sym, radial)]
    assert [f.degrees()[1] for f in (g1, g2, g3)] == [4, 4, 7]
    for pol in [g1.resultant(p, 1), g2.resultant(g3, 1)]:
        assert pol.subs({2: Q(5, 8)})
        print(
            "Resultant in b, degrees of factors:",
            [(f.degrees()[2], n) for f, n in pol.factor()[1]],
        )


if __name__ == "__main__":
    high()
    oblique()
