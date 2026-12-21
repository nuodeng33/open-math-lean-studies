from b_angle_escape import Psi, b, r, s, x, z

u, v, d, c, y, j = s.symbols("u v d c y j")
ws = (x, r, z, b)


def wg(P, n):
    return s.expand(
        sum(
            k * u ** (n - i - 2 * l - 2 * m - 3 * p) * x**i * r**l * z**m * b**p
            for (i, l, m, p), k in s.Poly(P, *ws).terms()
        )
    )


LL = wg(b**2 + (4 - 6 * z) * b - z**3 + 6 * z**2 - 5 * z + 1, 6)
HH = wg((3 * z - 2) * b + z**3 - 4 * z**2 + 3 * z - s.Rational(4, 7), 7)
PP = wg(256 * Psi, 6) - LL
M = s.Matrix(
    [
        [
            wg(2 * (-3 * b * z + 6 * b + 6 * z**2 - 10 * z + 3), 5),
            wg(-6 * b - 3 * z**2 + 12 * z - 5, 4),
        ],
        [wg(-6 * b - 3 * z**2 + 12 * z - 5, 4), wg(2 * (b - 3 * z + 2), 3)],
    ]
)
g = s.Matrix([wg(4 * b + z**3 - 5 * z + 2, 6), wg(-3 * b + 4 * z - 2, 5)])
R0 = wg(2 * b - 2 * z + s.Rational(6, 7), 7)
gx = s.Matrix([PP.diff(x), PP.diff(r)])
U = s.Matrix([x, r])
W = s.Matrix([y, j])
P = HH + c * (R0 + g.dot(U)) + g.dot(W) + U.dot(M * W) + v * LL + d * PP
m = M.subs(u, 0)
g0 = g.subs(u, 0)
gx0 = gx.subs(u, 0)
U0 = (-m.inv() * g0).applyfunc(s.factor)
W0 = (c * U0 - d * m.inv() * gx0.subs({x: U0[0], r: U0[1]})).applyfunc(s.factor)
sub = {u: 0, x: U0[0], r: U0[1], y: W0[0], j: W0[1]}
E = [s.factor(P.diff(i).subs(sub)) for i in (u, z, b)]
Q = s.factor((6 * x * y - 2 * v**2 + d * (20 * v - 24 * x)).subs(sub))
Fx = -8 * v**3 + (-4 * v**2 + 6 * z) * x + 2 * v * r
Fy = -8 * c * v**3 + (-4 * v**2 + 6 * z) * y + 2 * v * j
A = 336 * v**2 - 768 * x**2 - 24 * z
L5 = s.factor(((x * (Fy + d * A) - (y - 4 * d) * Fx) / d).subs(sub))


def numerator(p):
    return s.cancel(p).as_numer_denom()[0]


LL0 = [numerator(f.subs(z, 1)) for f in E]
mat, rhs = s.linear_eq_to_matrix(LL0, (c, v, d))
cols = [s.factor(mat.det())]
for k in range(3):
    C = mat.copy()
    C[:, k] = rhs
    cols.append(s.factor(C.det()))
assert s.degree(s.cancel(s.gcd_list(cols) / (4 * b**2 + 3) ** 7), b) == 0
sub0 = {z: 1, c: cols[1] / cols[0], v: cols[2] / cols[0], d: cols[3] / cols[0]}
q0, k0 = [numerator(f.subs(sub0)) for f in (Q, L5)]
assert s.degree(s.gcd(q0, k0), b) == 0
assert s.degree(s.gcd(q0, numerator(5 * sub0[c] - 8)), b) == 0
print("u=0, w!=0 mixed and ordinary pass")
