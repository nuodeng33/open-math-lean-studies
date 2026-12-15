"""B13. Exact blow-up and jet checks for UNBOUNDED.md."""

import sympy as S
from reduction import A, a, c, d, f, g, h, k, normalized, psi, r, theta

if not __debug__:
    raise RuntimeError("Run with assertions.")

l, M, j, w, U, T, t, x = S.symbols("l M j w U T t x")
f0 = [
    q
    + (U * t**2 * f[i - 2] / 2 if i >= 2 else 0)
    + (T * t**3 * f[i - 3] / 2 if i >= 3 else 0)
    for i, q in enumerate(f)
]
g0 = [
    q
    + (U * t**2 * g[i - 2] / 2 if i >= 2 else 0)
    + (T * t**3 * g[i - 3] / 2 if i >= 3 else 0)
    for i, q in enumerate(g)
]
ps = [
    q
    - (U * t**2 * psi[i - 2] / 2 if i >= 2 else 0)
    - (T * t**3 * psi[i - 3] / 2 if i >= 3 else 0)
    for i, q in enumerate(psi)
]
ph = [S.S.One, A / 2, g[2] - U * t**2 / 2]
base = [S.expand(q) for q in normalized(f0, g0, ph, ps, a, k, h)]
# M=1/b, with b=k+A*h.  Omit u^2 t^21 M^4, which is above every cut.
vals = {k: 1 / M - A * h, a: l * t / M - A / M + (A * A - d) * h}
rows = [S.cancel(q.subs(vals) * M ** (1 + int(i > 2))) for i, q in enumerate(base)]
rows[0] -= j * t**2
rows[1] -= w * t**3
v = S.Symbol("v")
rows[2] -= v * t**4
H = 35 * A**3 + 12 * A * U * t**2 - 60 * A * d - 8 * T * t**3 + 24 * r
assert all(
    not S.expand(x.subs(M, 0) - y)
    for x, y in zip(
        rows,
        [
            d + A * (l * t - A) - j * t**2,
            r + d * (l * t - A) - w * t**3,
            c + r * (l * t - A) + h / 2 - v * t**4,
            (4 * l * t - A) / 8,
            -H / 16,
        ],
    )
)
print("All M=0 rows, including the bounded-shape exclusion, passed.")


def low(q, m):
    out = 0
    for (i, j, z, n, p), co in S.Poly(q.subs(c, 1), A, d, r, t, M).terms():
        degree = i + 2 * j + 3 * z + n + 3 * p
        assert degree % 4 == m % 4
        if degree <= m:
            out += co * A**i * d**j * r**z * t**n * M**p
    return S.expand(out)


jet = [low(q, j) for q, j in zip(rows, [2, 3, 0, 1, 3])]
expect = [
    d + A * (l * t - A) - j * t**2,
    r + d * (l * t - A) - w * t**3 + M * (h**2 + 4 * h + 3) / 4,
    1 + h / 2,
    (4 * l * t - A) / 8,
    -(H + 24 * M * (h + 1) ** 2) / 16,
]
assert all(not S.expand(x - y) for x, y in zip(jet, expect))
J = (
    S.Matrix([q.subs({c: 1, t: 0}) for q in rows])
    .jacobian([A, d, r, h, M])
    .subs({A: 0, d: 0, r: 0, h: -2, M: 0})
)
print("Jacobian of the five regular rows:", J)
assert J.det() != 0
D = j + 12 * l**2
S0 = w + 3 * l * D
C0 = 14 * l**3 - 21 * l * j / 2 + 3 * l * U - T / 2 + 3 * w / 2
m0 = -8 * C0 / 15
sol = {A: 4 * l * t, d: D * t**2, r: (S0 + m0 / 4) * t**3, h: -2, M: m0 * t**3}
assert all(not S.expand(q.subs(sol)) for q in jet)
th = theta - 3 * A * U * t**2 / 4 + T * t**3 / 2
assert not S.expand(th.subs(sol) + 4 * C0 * t**3 / 5)
print("Weight-3 jets, solution and theta guard checked.")
