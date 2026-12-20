"""Symbolic support and principal forms for B's stationary curve at infinity."""

from flint import fmpq_mpoly_ctx

names = ["u", "v", "d", "w", "s", "e", "t", "r", "A", "B", "k", "l", "chi", "y28"]
names.extend(f"T{i}" for i in range(6, 30))
ctx = fmpq_mpoly_ctx.get(names, "lex")
gs = ctx.gens()
u, v, d, w, s, e, t, r, A, B, k, l, chi, y28 = gs[:14]
one = ctx.constant(1)
zero = ctx.constant(0)
pb = A + k
qb = B + l
g = chi + A * l + B * k
Y = [
    one,
    zero,
    A + 2 * pb,
    B + 2 * qb,
    y28,
    2 * g + 2 * pb * qb + chi + 2 * pb * B + 2 * qb * A,
] + list(gs[14:])
Z = [
    one,
    zero,
    pb,
    qb,
    u,
    g,
    v + k * u,
    d + l * u,
    w + k * v,
    r + k * d + l * v,
    k * w + l * d + s,
    l * w + e,
    t,
]


def sub(f, **values):
    return f.compose(*(values.get(key, q) for key, q in zip(names, gs)))


def potential():
    a = [one]
    for i in range(1, 30):
        a.append(Y[i] - sum(Z[j] * a[i - j] for j in range(1, min(i, 12) + 1)))
    b = sum(
        x * sum(a[21 + 12 - j] * Z[j].derivative(i) for j in range(4, 13))
        for i, x in enumerate(gs[:7])
    )
    f = ctx.from_dict({m: c / sum(m[:7]) for m, c in b.to_dict().items()})
    for i in range(7):
        assert f.derivative(i) == sum(
            a[33 - j] * Z[j].derivative(i) for j in range(4, 13)
        )
    return f


def normal(f):
    c = f.derivative(6)
    ds = s - c.derivative(5) / 2
    de = e - c.derivative(4) / 2
    f = sub(f, s=s + ds, e=e + de)
    dt = t - f.derivative(4).derivative(5) / 2 - k * s
    f = sub(f, t=t + dt)
    a = f.derivative(6).derivative(6) / 2
    g = f.derivative(6) - 2 * a * t - 2 * s * e
    b = f.derivative(4).derivative(4) / 2 + l * s + k * e
    c = f.derivative(4) - 2 * b * s + l * s**2 + 2 * k * s * e - 2 * e * t
    h = f.derivative(5) + k * s**2 - e**2 - 2 * s * t
    j = (
        f
        - t * (a * t + g + 2 * s * e)
        - s * (b * s + c)
        - h * e
        + (l * s**3 + 3 * k * s * s * e - e**3) / 3
    )
    for x in (ds, de, dt, a, g, c, h, b, j):
        assert all(not x.derivative(i) for i in (4, 5, 6))
    return ds, de, dt, a, g, c, h, b, j


def head(f, weight, level):
    return ctx.from_dict(
        {
            m: c
            for m, c in f.to_dict().items()
            if sum(m[i] * v for i, v in enumerate(weight)) == level
        }
    )


def cap(f):
    D = {(m[0] + 2 * m[3], m[1] + m[2] + m[7]) for m in f.to_dict()}
    return sorted(
        (a, b)
        for a, b in D
        if not any(i >= a and j >= b and (a, b) != (i, j) for i, j in D)
    )


def verify():
    f = potential()
    ds, de, dt, a, G, P, Q, C, J = normal(f)
    caps = (
        [(1, 1), (2, 0)],
        [(1, 1), (2, 0)],
        [(0, 2), (1, 1), (3, 0)],
        [(0, 1)],
        [(0, 3), (2, 2), (3, 1), (4, 0)],
        [(1, 3), (2, 2), (4, 1), (5, 0)],
        [(1, 3), (2, 2), (4, 1), (5, 0)],
        [(0, 2), (1, 1), (2, 0)],
        [(0, 5), (2, 4), (3, 3), (5, 2), (6, 1), (7, 0)],
    )
    assert tuple(cap(x) for x in (ds, de, dt, a, G, P, Q, C, J)) == caps

    def part(f0, i, j):
        return ctx.from_dict(
            {
                m: c
                for m, c in f0.to_dict().items()
                if (m[0] + 2 * m[3], m[1] + m[2] + m[7]) == (i, j)
            }
        )

    assert a.derivative(7) == 1
    assert all(not q.derivative(3) for q in (ds, de))
    assert part(J, 6, 1).derivative(3).derivative(3).derivative(3) == 6 * (
        (B - 2 * l) * v + (A - 2 * k) * d - r
    )
    assert part(J, 7, 0).derivative(3).derivative(3).derivative(3).derivative(3) == 0
    h = chi - A * l - B * k + 2 * k * l
    x = v - (A - k) * u
    y = d - (B - l) * u
    K = (1, 1, 1, 2, 2, 2, 3, 1)
    assert max(sum(m[j] * b for j, b in enumerate(K)) for m in f.to_dict()) == 7
    assert -head(f, K, 7).derivative(6).derivative(3) == 3 * (
        2 * x * y + 2 * r * u - h * u * u
    )
    assert G.derivative(3).derivative(3) == 0
    assert C.derivative(3) == 0
    assert part(G, 2, 2) == -6 * d * v * (u**2 + w)
    assert part(C, 0, 2) == -3 * v * d
    f4 = 7 * u**4 - 6 * u**2 * w - 3 * w**2
    assert part(P, 4, 1) == d * f4 and part(Q, 4, 1) == v * f4
    assert part(P, 1, 3) == -15 * d * u * v**2
    assert part(Q, 1, 3) == -5 * u * v**3
    assert part(J, 2, 4) == -5 * d * v**3 * (5 * u**2 + w)
    assert part(J, 5, 2) == 8 * d * u * v * (3 * u**4 - u**2 * w - 3 * w**2)
    for R, V, C1, C2 in [(P, d, B, l), (Q, v, A, k)]:
        R5 = part(R, 5, 0)
        assert R5 == u * (
            C1 * (-3 * u**4 + u**2 * w + 3 * w**2)
            + C2 * (-(u**4) + 4 * u**2 * w - 3 * w**2)
        )
        assert R5 + (C1 - C2) * u * f4 == (C1 - 2 * C2) * u**3 * (4 * u**2 - 5 * w)
        assert part(R, 4, 1).derivative(3) == -6 * V * (w + u**2)

    W = (1, 2, 2, 2, 3, 3, 4, 2)
    assert max(sum(m[j] * x for j, x in enumerate(W)) for m in f.to_dict()) == 10
    M = head(f, W, 10)
    assert M.derivative(3) == v * d * (4 * v**2 - 6 * t)
    assert sub(M.derivative(5), t=2 * v**2 / 3) == -5 * s * v**2 / 3
    N = sub(M, t=2 * v**2 / 3, s=zero)
    assert N.derivative(0) == -4 * u * d * v**3
    assert N.derivative(2) == -2 * u**2 * v**3 + 4 * v**2 * d**2
    assert all(not N.derivative(i) for i in range(3, 7))
    print("normal form, all support bounds and secondary leading system PASS")


def two_forms():
    import sympy as sp

    u0, F, H = sp.symbols("u F H")
    w0 = F * H / 3 - u0**2
    a = (F + H) * (7 * u0**4 - 6 * u0**2 * w0 - 3 * w0**2) + 8 * u0 * (
        3 * u0**4 - u0**2 * w0 - 3 * w0**2
    )
    b = -15 * u0 * F - 5 * u0 * H - 5 * (5 * u0**2 + w0) - 3 * F**2
    x = sp.expand(3 * a)
    y = sp.expand(-3 * b)
    assert (
        x
        == -(F**3) * H**2
        - F**2 * H**3
        - 8 * F**2 * H**2 * u0
        + 40 * F * H * u0**3
        + 30 * F * u0**4
        + 30 * H * u0**4
        + 24 * u0**5
    )
    assert y == 9 * F**2 + 5 * F * H + 45 * F * u0 + 15 * H * u0 + 60 * u0**2
    assert sp.hessian(y, (F, H, u0)).det() != 0
    # No singularity or tangency on u=1.
    x1 = x.subs(u0, 1)
    y1 = y.subs(u0, 1)
    assert list(sp.groebner([x1, x1.diff(F), x1.diff(H)], F, H)) == [1]
    jac = x1.diff(F) * y1.diff(H) - x1.diff(H) * y1.diff(F)
    assert list(sp.groebner([x1, y1, jac], F, H)) == [1]
    print("intermediate quintic, conic and transverse intersection PASS")


if __name__ == "__main__":
    verify()
    two_forms()
