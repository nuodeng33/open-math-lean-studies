"""Exact formal checks for the two additional centers at sigma=0. python-flint 0.9.0."""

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
zr = [one]
z = [one]
for i in range(1, 22):
    zr.append(-sum(rev[j] * zr[i - j] for j in range(1, min(i, 12) + 1)))
    z.append(Y[i] - sum(rev[j] * z[i - j] for j in range(1, min(i, 12) + 1)))
m = [sum(z[i - j] * zr[j] for j in range(i + 1)) for i in range(14)]
m3 = [sum(m[i - j] * zr[j] for j in range(i + 1)) for i in range(10)]
J = (
    m3[9]
    + 3 * k * m3[7]
    + 3 * l * m3[6]
    + 3 * k**2 * m3[5]
    + 6 * k * l * m3[4]
    + (3 * l**2 + k**3) * m3[3]
    + 3 * k**2 * l * m3[2]
    + l**3
) / 3
theta1 = theta + m[9] / 2
Re = z[21].derivative(3)
J0 = subst(J, v=x + (A - k) * u, d=y + (B - l) * u, theta=theta1)
R0 = subst(Re, v=x + (A - k) * u, d=y + (B - l) * u, theta=theta1)

assert J0.derivative(0) == h and J0.derivative(12) == q and J0.derivative(13) == p
assert R0.derivative(0).derivative(0) == 6 * h
assert R0.derivative(12).derivative(13) == -6
for i in (0, 12, 13):
    for j in (0, 12, 13):
        if (i, j) not in [(0, 0), (12, 13), (13, 12)]:
            assert R0.derivative(i).derivative(j) == 0
assert (
    J0 - R0.derivative(0) / 6 + p * R0.derivative(12) / 6 + q * R0.derivative(13) / 6
    == 0
)


# The cubic in w,s,e obtained by a third variation of Phi.
def conv(f, g):
    return [
        sum(
            (
                f[j] * g[i - j]
                for j in range(max(0, i + 1 - len(g)), min(i + 1, len(f)))
            ),
            zero,
        )
        for i in range(len(f) + len(g) - 1)
    ]


a0 = [w, zero, k * w + s, l * w + e]
a3 = conv(conv(a0, a0), a0)
P3 = sum(a3[i] * m3[9 - i] for i in range(10)) / 3
assert P3.derivative(1) == w * w * (q * w - 3 * e)
assert P3.derivative(2) == w * w * (p * w - 3 * s)
assert 3 * subst(P3, w=zero) == e**3 - 3 * k * e * s**2 - l * s**3
assert subst(P3, e=zero, s=zero) == w**3 * J
assert z[21].derivative(3).derivative(3) == zero
assert z[21].derivative(3).derivative(4) == z[21].derivative(3).derivative(5) == zero
assert z[21].derivative(4).derivative(5) == 2
print("S and J translation identity, cubic and mixed powers OK")


def verify():
    import sympy as sp

    W, T, R, r = sp.symbols("W T R r")
    h, p, q = sp.symbols("h p q")
    A = sp.Matrix([[6 * h, 0, 0], [0, 0, -6], [0, -6, 0]])
    c = sp.Matrix([h, q, p])
    gamma = (c.T * A.inv() * c)[0]
    assert sp.cancel(gamma - (h - 2 * p * q) / 6) == 0
    assert A.det() == -216 * h
    f = R * W * T - gamma * W**5 / (2 * T) - T**2 / 2
    assert sp.cancel(f.diff(W) - T * (R - 5 * gamma * W**4 / (2 * T**2))) == 0
    assert sp.cancel(f.diff(T) - W * (R + gamma * W**4 / (2 * T**2)) + T) == 0
    H = sp.hessian(f, (W, T))
    H = H.subs(
        {h: 2 * p * q + 6 * 2 * R / (5 * r**2), W: 6 * R * r / 5, T: 36 * R**2 * r / 25}
    )
    assert sp.cancel(H.det() - 12 * R**2 / 5) == 0
    print("Hessian, two centers, 12R^2/5 OK")


if __name__ == "__main__":
    verify()
