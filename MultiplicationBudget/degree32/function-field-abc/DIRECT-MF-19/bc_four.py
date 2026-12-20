"""BC-FOUR. Generic Laurent identities and weighted leading forms over Q."""

from flint import fmpq as Q
from flint import fmpq_mpoly_ctx

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

names = [
    "A",
    "B",
    "x",
    "y",
    "z",
    "s12",
    "s10",
    "s9",
    "s8",
    "s7",
    "s6",
    "s5",
    "s4",
    "s3",
    "s2",
    "s1",
    "s0",
    "tau",
    "al",
    "be",
    "de",
]
ring = fmpq_mpoly_ctx.get(tuple(names))
(A, B, x, y, z, s12, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, tau, al, be, de) = (
    ring.gens()
)
one = ring.constant(1)
zero = ring.constant(0)


def mul(f, g):
    return [
        sum(
            (
                f[i] * g[d - i]
                for i in range(max(0, d + 1 - len(g)), min(d + 1, len(f)))
            ),
            zero,
        )
        for d in range(18)
    ]


def inv(f):
    assert f[0] == one
    g = [one]
    for d in range(1, 18):
        g.append(-sum((f[i] * g[d - i] for i in range(1, min(d + 1, len(f)))), zero))
    return g


# Reversed coefficients. Only slots 30 through 15 are used.
S = [one, zero, x, y, s12, z, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0]
Y = mul(S, S)
Y[17] += tau
# A pure Y20 shift, keeping Y16 fixed by shifting the constant of S.
dy = [zero] * 17
dy[12], dy[14], dy[15], dy[16] = one, -x, -y, x * x - s12
shifted = [a + al * d for a, d in zip(S, dy)]
change = [t - a for t, a in zip(mul(shifted, shifted), mul(S, S))]
change[17] += al * (4 * x * y - 2 * z)
assert change == [zero] * 12 + [2 * al] + [zero] * 5
k, l = x - 3 * A / 2, y - 3 * B / 2
chi = (5 * A * B - A * Y[3] - B * Y[2]) / 2 + Y[5] / 3 - Y[2] * Y[3] / 6
h = chi - A * l - B * k + 2 * k * l
u, v = 2 * k - A, 2 * l - B
lam = 2 * u * v - h
assert h == 5 * u * v / 8 - (x * y - 4 * z / 3) / 2
H = [one, zero, A, B, zero, chi, zero, zero, zero]
L = [one, zero, k, l, zero]


def leading_product():
    return mul(mul(mul(H, H), H), mul(L, L))


for i in (4, 6, 7):
    H[i] = (Y[i] - leading_product()[i]) / 3
tail = [a - b for a, b in zip(Y, leading_product())]
assert not any(tail[:8])
p = tail[9] / 3
ell = mul(H, inv(L))
r = mul(Y, inv(mul(H, H)))
m = mul(r, inv(L))
f = mul(m, inv(L))
assert 3 * p == f[9]
n = m[13]
D = -3 * p * p / 4 - h * n
j = (
    2 * h * (u * m[15] - v * m[14])
    + p * (u * f[11] - v * f[10])
    + 2 * n * (u * ell[7] - v * ell[6])
)
M1 = 6 * h * h * m[14] + 3 * h * p * f[10] + 6 * h * n * ell[6] + 5 * n * p * u
M2 = 6 * h * h * m[15] + 3 * h * p * f[11] + 6 * h * n * ell[7] + 5 * n * p * v
R = h * h * (r[17] - 2 * p * tail[8]) + p**3 + 2 * h * p * n
assert 3 * h * j == u * M2 - v * M1


def low_derivatives(g):
    return tuple(g.derivative(names.index(i)) for i in ("s4", "s2", "s1", "s0", "tau"))


assert D.derivative(names.index("s3")) == -2 * h
for g in (p, n, D):
    assert low_derivatives(g) == (zero,) * 5
assert low_derivatives(M1) == (-6 * h * h * A, 12 * h * h, zero, zero, zero)
assert low_derivatives(M2) == (-6 * h * h * B, zero, 12 * h * h, zero, zero)
assert low_derivatives(R) == (
    2 * h * h * (A * B - z / 3),
    v * h * h,
    u * h * h,
    zero,
    h * h,
)
P, Q0 = A - 2 * al, B - 2 * be
Delta = P * v - Q0 * u
s = 2 * (A * B - z / 3) + v * al + u * be + de
FC = 6 * Delta * R - 3 * s * h * j  # 6 h^2 times F_C in the text
FB = FC - lam * (P * M2 - Q0 * M1)
for g in (FB, FC):
    a4, a2, a1, a0, at = low_derivatives(g)
    assert not a0 and not (a4 + al * a2 + be * a1 + de * at)


def weight(e):
    return 2 * e[0] + 3 * e[1]


def top(g, d):
    assert max(map(weight, g.monoms())) == d
    return ring.from_dict({e: c for e, c in g.terms() if weight(e) == d})


D0 = -5 * B**2 * (20 * B**4 - 440 * A**3 * B**2 + 143 * A**6) / 48
j0 = -715 * A**8 * B**2 / 3 + 8305 * A**5 * B**4 / 6 - 1210 * A**2 * B**6 / 3
assert top(D, 18) == D0 and top(j, 22) == j0
assert top(FB, 32) == 105 * A**2 * B**2 * j0
assert top(FC, 32) == -60 * A**2 * B**2 * j0
for g in (FB, FC):
    assert all(weight(e) <= 18 for p0 in low_derivatives(g) for e in p0.monoms())

# At Delta = 0 put (u,v) = B*(x/2-2 al, y/2-2 be), reusing B as a parameter.
cx, cy = x / 2 - 2 * al, y / 2 - 2 * be
aa, bb = x / 2 - B * cx / 4, y / 2 - B * cy / 4
st = 2 * (aa * bb - z / 3) + B * (cy * al + cx * be) + de
lt = 11 * B**2 * cx * cy / 8 + (x * y - 4 * z / 3) / 2
assert st.derivative(1).derivative(1) == cx * cy / 4
bt = B * st + (1 - B / 4) * lt
assert bt.derivative(1).derivative(1).derivative(1) == -Q(21, 16) * cx * cy
print("BC-FOUR OK. D,j weights 18,22. F_B/j -> 7/40 and F_C/j -> -1/10.")
