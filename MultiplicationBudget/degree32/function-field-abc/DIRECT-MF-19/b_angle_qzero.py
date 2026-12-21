"""Supplementary rank-one compatibility for B-ANGLE-QOUT at beta -> 0."""

import sympy as s

u, z, b, l, a, p, v, y, j, x, r = s.symbols("u z b l a p v y j x r")
U = s.Matrix([x, r])
W = s.Matrix([y, j])
H = (
    (3 * u**2 * z - 2 * u**4) * b
    + u * z**3
    - 4 * u**3 * z**2
    + 3 * u**5 * z
    - 4 * u**7 / 7
)
L = b**2 + (4 * u**3 - 6 * u * z) * b - z**3 + 6 * u**2 * z**2 - 5 * u**4 * z + u**6
g = s.Matrix(
    [
        4 * b * u**3 + z**3 - 5 * u**4 * z + 2 * u**6,
        -3 * b * u**2 + 4 * u**3 * z - 2 * u**5,
    ]
)
M = s.Matrix(
    [
        [
            12 * b * u**2 - 6 * b * z + 12 * u * z**2 - 20 * u**3 * z + 6 * u**5,
            -6 * b * u - 3 * z**2 + 12 * u**2 * z - 5 * u**4,
        ],
        [
            -6 * b * u - 3 * z**2 + 12 * u**2 * z - 5 * u**4,
            2 * b - 6 * u * z + 4 * u**3,
        ],
    ]
)
C = (
    (-10 * u**3 / 3 + 4 * u * z - b) * x**3
    + (6 * u**2 - 3 * z) * x**2 * r
    - 3 * u * x * r**2
    + r**3 / 3
)
F = H + p * U.dot(g) + U.dot(M * W) + v * L + a * C
E = [s.expand(F.diff(k)) for k in (x, r, u, z, b, y, j)]
Q = 6 * x * y - 2 * v**2 + 6 * u * v - 3 * u**2
F0 = -8 * v**3 + 20 * v**2 * u - 18 * v * u**2 + 5 * u**3
M5 = 2 * v * (y * r - x * j) - p * x * F0 - 3 * a * x**3
from flint import fmpz_mpoly_ctx

ctx = fmpz_mpoly_ctx.get(("z", "l"))


def conv(P):
    P = s.Poly(s.expand(P), z, l, domain="ZZ")
    return ctx.from_dict({m: int(c) for m, c in P.terms()})


def det(M):
    if len(M) == 1:
        return M[0][0]
    return sum(
        (-1) ** j * v * det([row[:j] + row[j + 1 :] for row in M[1:]])
        for j, v in enumerate(M[0])
    )


def slope():
    sub = {u: 1, x: 1, r: l}
    f1, f2 = [f.subs(sub) for f in E[5:]]
    M0 = conv(s.resultant(f1, f2, b))
    b0 = s.solve(f2, b)[0]
    mat, rhs = s.linear_eq_to_matrix(
        [s.cancel(3 * f.subs(sub).subs(b, b0) * (2 * l - 6) ** 2) for f in E[:5]],
        y,
        j,
        v,
        p,
        a,
    )
    mo = [[conv(mat[i, j]) for j in range(5)] for i in range(5)]
    ro = [conv(rhs[i]) for i in range(5)]
    ds = [det(mo)] + [
        det([row[:j] + [v] + row[j + 1 :] for row, v in zip(mo, ro)]) for j in range(5)
    ]
    d, yy, jj, vv, pp, aa = ds
    q0 = 6 * yy * d - 2 * vv**2 + 6 * vv * d - 3 * d**2
    M1 = (
        2 * vv * (yy * ctx.gens()[1] - jj) * d**2
        - pp * (-8 * vv**3 + 20 * vv**2 * d - 18 * vv * d**2 + 5 * d**3)
        - 3 * aa * d**3
    )
    R1 = M0.resultant(q0, "z")
    R2 = M0.resultant(M1, "z")

    assert R1.gcd(R2).primitive()[1] == (ctx.gens()[1] - 3) ** 51


def other():
    for sub in [{u: 1, x: 0, r: 1}, {u: 0, z: 1, x: 1}, {u: 1, x: 1, r: 3}]:
        vars = [q for q in (y, j, v, p, a, z, b, r) if q not in sub]
        ff = [f.subs(sub) for f in [*E, Q, M5]]
        assert s.groebner(ff, *vars, order="grevlex").contains(s.Integer(1))


if __name__ == "__main__":
    slope()
    other()
    print("beta zero directions PASS")
