"""Exact Jacobian verification for B-EXCHANGE (16)."""

import sympy as sp

X = sp.Symbol("X")
H = X**8 + X**3
L = X**4
a, b = 1, -1
E = [X**4, X**2, X, 1]
E2 = [X**8, X**6, X**5, X**4, X**3, X**2, X, 1]
P, C, W = sum(E), sum(E[:-1]), sum(E2)
g, j = 1, 1

A = H * (L + a) + P
B = H**2 * (L + b) + H * C + W
dH = (L + a) * B + A * (2 * H * (L + b) + C) + g
dL = H * B + A * H**2 + 2 * j * L
cols = [dH * f for f in [X**6, X**5, X**3] + E[:-1]]
cols += [dL * f for f in E[1:3]]
cols += [f * B for f in [H] + E]
cols += [A * f for f in [H**2] + [H * q for q in E[:-1]] + E2]
cols += [H, L**2]
rows = [3] + list(range(5, 31))
J = sp.Matrix([[sp.expand(f).coeff(X, i) for i in rows] for f in cols]).T
assert J.shape == (27, 27)
delta = J.det()
assert delta == -182736
print(delta)
