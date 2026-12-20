"""Exact formal checks for the 22 simple centers. python-flint 0.9.0."""

from flint import fmpq_mpoly_ctx

var = [
    "u",
    "v",
    "d",
    "w",
    "s",
    "e",
    "A",
    "B",
    "k",
    "l",
    "chi",
    "theta",
    "x",
    "y",
    "y28",
]
var.extend(f"T{i}" for i in range(6, 22))
ctx = fmpq_mpoly_ctx.get(var, "lex")
gens = ctx.gens()
u, v, d, w, s, e, A, B, k, l, chi, theta, x, y = gens[:14]
R = {i: gens[i + 9] for i in range(6, 22)}
zero = ctx.constant(0)
one = ctx.constant(1)
y28 = gens[14]
h = chi - A * l - B * k + 2 * k * l
p = A - 2 * k
q = B - 2 * l


def subst(f, **kw):
    return f.compose(*(kw.get(n, v) for n, v in zip(var, gens)))


def check():
    a, b = A + k, B + l
    g = chi + A * l + B * k
    rev = [
        one,
        zero,
        a,
        b,
        u,
        g,
        v + k * u,
        d + l * u,
        w + k * v,
        theta + k * d + l * v,
        k * w + l * d + s,
        l * w + e,
        zero,
    ]
    Y = [
        one,
        zero,
        A + 2 * a,
        B + 2 * b,
        y28,
        2 * g + 2 * a * b + chi + 2 * a * B + 2 * b * A,
    ] + list(R.values())
    z = [one]
    for i in range(1, 22):
        z.append(Y[i] - sum(rev[j] * z[i - j] for j in range(1, min(i, 12) + 1)))
    f = z[21]
    assert f.derivative(30) == one
    # T17=Y15,T15=Y17,T14=Y18,T13=Y19
    for code, field in [(17, 0), (15, 1), (14, 2), (13, 3)]:
        r = f.derivative(code + 9)
        assert r.derivative(field) == -one
        assert not any(r.derivative(i) for i in range(field + 1, 6))
    assert f.derivative(3).derivative(3) == zero
    assert f.derivative(4).derivative(4) == f.derivative(5).derivative(5) == zero
    assert f.derivative(4).derivative(5) == 2
    assert f.derivative(4).derivative(3) == f.derivative(5).derivative(3) == zero
    # Eliminate s,e and shear two coordinates
    aa = -(f.derivative(5) - 2 * s) / 2
    bb = -(f.derivative(4) - 2 * e) / 2
    F = subst(subst(f, s=aa, e=bb), v=x + (A - k) * u, d=y + (B - l) * u)
    S = F.derivative(3)
    M = F - w * S

    # x and y have indices 12,13
    def degpart(poly, n):
        return ctx.from_dict(
            {m: c for m, c in poly.to_dict().items() if m[0] + m[12] + m[13] == n}
        )

    def deg(poly):
        return max(m[0] + m[12] + m[13] for m in poly.to_dict())

    J = 2 * x * y - h * u * u
    assert deg(S) == 2 and degpart(S, 2) == -3 * J
    assert deg(M) == 4
    assert (
        2 * degpart(M, 4)
        == -5 * u**3 * ((p * q + 2 * h) * u + 2 * p * y + 2 * q * x) - 6 * u**2 * J
    )
    assert subst(degpart(M, 3), u=zero, y=zero) == (B - l) * x**3
    assert subst(degpart(M, 3), u=zero, x=zero) == -(y**3)
    assert (p * q + 2 * h) ** 2 - 8 * h * p * q == (p * q - 2 * h) ** 2
    print(
        "four pivots, Schur pair, affine quadric, quartic and both axis cubic jets OK"
    )


if __name__ == "__main__":
    check()
