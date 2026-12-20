"""B angles, pq=0, h!=0. Checks for B-ANGLE-ZERO.md."""

import sympy as s

import b_angles as a

H, L, z, b, V, D, M = a.H, a.L, a.z, a.b0, a.T, a.D, a.M
Q = -2 * V**2 + 6 * V - 3
R = 7 * H + 6 * V * L
F, G = [(H + V * L).diff(i) for i in (z, b)]
pol = s.resultant(s.resultant(G, F, b), s.resultant(G, R, b), z)
assert s.gcd(pol, Q) == 1
assert s.Poly(pol, V).degree() == 12

A = 6 * L
B = -7 * H
pol2 = -2 * B**2 + 6 * A * B - 3 * A**2
eq = [
    s.expand(6 * M[1, 1] * A * (A * H.diff(i) + B * L.diff(i)) - pol2 * D.diff(i))
    for i in (z, b)
]
assert s.degree(s.gcd(*(s.resultant(D, f, b) for f in eq)), z) == 0
assert s.degree(s.gcd(s.resultant(D, H, b), s.resultant(D, L, b)), z) == 0
assert a.red(a.sQ.subs(a.c, 0)) != 0
assert s.Poly(a.a3, z).is_irreducible

t, w, x, y, T = s.symbols("t w x y T")
sub = {
    a.u: 0,
    a.p: 0,
    a.q: 0,
    a.s: 3 * w * w * x / (2 * t),
    a.e: 3 * w * w * y / (2 * t),
    a.X: x,
    a.Y: y,
}
for eq1, i in [(6 * t * x * y - T * w * w, w), (T * t - 6 * w * x * y, t)]:
    m, n = a.new.diff(i).subs(sub).as_numer_denom()
    m1 = s.rem(s.expand(m), 4 * t**2 + 3 * w**3, t)
    assert (
        s.rem(s.expand(m1 - n * (3 if i == w else 2) * eq1), 4 * t**2 + 3 * w**3, t)
        == 0
    )
print("pq zero noncollapsed exclusion PASS")
