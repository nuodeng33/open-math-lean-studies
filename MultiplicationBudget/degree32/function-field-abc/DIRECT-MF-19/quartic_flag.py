"""Exact quartic coordinates, chart guard and target pivots for QUARTIC-FLAG.md."""

import sympy as sp

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")
a, b, c, A, B, D, F, g, l, w, m, q, t, x = sp.symbols("a b c A B D F g l w m q t x")
e = x**4 + a * x**2 + b * x + c
C = e**2 + A * x**2 * e + B * x * e + g * x**3
M = e**3 + D * x**2 * e**2 + F * x * e**2 + l * x**3 * e


def coeff(f, i):
    return sp.Poly(f, x).nth(i)


A0, B0, g0 = (coeff(C, i) for i in [6, 5, 3])
D0, F0, l0 = (coeff(M, i) for i in [10, 9, 7])
guard = sp.expand(g0 - A0 * (F0 - B0) - B0 * (D0 - A0) + 2 * (D0 - A0) * (F0 - B0))
form = sp.expand(l0 - g0 - A0 * F0 - B0 * D0 + 2 * A0 * B0)
assert sp.expand(form - l + g + A * F + B * D - 2 * A * B) == 0
V = sp.expand(C * M**2 - e**8)
assert coeff(V, 30) == A + 2 * D and coeff(V, 29) == B + 2 * F
subs = {D: -A / 2, F: -B / 2, l: g - 3 * A * B}
assert sp.expand(coeff(V, 27).subs(subs) - 3 * g + 15 * A * B / 2) == 0
assert sp.expand(guard.subs(subs) - g - 15 * A * B / 2) == 0
print("flag and target exact")
S = sp.symbols("s:17")
X = sp.Symbol("X")
x0 = S[14]
y = S[13]
a = x0 / 4
b = y / 4
c = S[12] / 4 - 3 * x0**2 / 32
Dq = S[10] / 2 - 3 * S[12] * x0 / 8 - 3 * y * y / 16 + 7 * x0**3 / 64
Dp = S[9] / 2 - 3 * S[12] * y / 8 + 3 * y * x0 * x0 / 64
H = x0 * y - 4 * S[11] / 3
Bst = (
    S[7]
    - S[10] * y / 2
    + 3 * S[12] * x0 * y / 8
    + y**3 / 8
    - y * x0**3 / 32
    - x0 * S[9] / 2
)
e0 = X**4 + a * X * X + b * X


def extract(e, f):
    u = {}
    for j in range(4):
        f, r = sp.div(f, e, X)
        for i in range(4):
            u[i, j] = sp.Poly(r, X).nth(i)
    return u


source = X**16 + sum(S[i] * X**i for i in range(15))
T = extract(e0, source)
R = extract(e0 + c, source)
assert sp.expand(T[3, 2] + 3 * H / 4) == 0
assert sp.expand(R[3, 2] + 3 * H / 4) == 0
assert sp.expand(R[2, 2] - 2 * Dq) == 0
assert sp.expand(R[1, 2] - 2 * Dp + 2 * a * T[3, 2]) == 0
assert sp.expand(R[3, 1] - T[3, 1] + 2 * c * T[3, 2]) == 0
assert sp.expand(R[3, 0] - T[3, 0] + c * T[3, 1] - c * c * T[3, 2]) == 0
assert sp.expand(R[2, 1] - T[2, 1] + 2 * c * T[2, 2]) == 0

assert not sp.expand(T[3, 1] - Bst + 9 * x0**2 * H / 64)
Dbar = sp.Symbol("Dbar")
bb = sp.Symbol("bb")
hh = sp.Symbol("hh")
axes = {S[11]: sp.solve(H - hh, S[11])[0], S[10]: sp.solve(Dq - Dbar, S[10])[0]}
axes[S[7]] = sp.solve(Bst - bb, S[7])[0].subs(axes)


def project(v):
    return sp.expand(v.subs(axes, simultaneous=True).subs({bb: 0, Dbar: 0, hh: 0}))


mq = project(T[3, 0])
root = [sp.Integer(1), sp.Integer(0)]
for i in range(2, 11):
    root.append(
        sp.expand((S[16 - i] - sum(root[j] * root[i - j] for j in range(1, i))) / 2)
    )
mu = project(root[10]) / 2
assert not sp.expand(
    T[3, 0]
    - mq
    + y * x0**2 * Dq / 32
    - x0**2 * Bst / 16
    - (9 * x0 * y**2 / 256 - 3 * x0**4 / 1024) * H
)
assert not sp.expand(T[2, 1] / 4 - mu - 3 * x0**2 * Dq / 32 + 9 * y * x0 * H / 128)
assert sp.degree(source - (e0 + c) ** 4, X) <= 11
low = sp.symbols("r:16")
rr = extract(e0 + c, sum(low[i] * X**i for i in range(16)))
assert rr[3, 3] == low[15]
assert not sp.expand(
    rr[3, 2]
    - low[11]
    + 3 * a * low[13]
    + 3 * b * low[14]
    - (6 * a * a - 3 * c) * low[15]
)
print("Square-root flags and both residual targets checked.")
