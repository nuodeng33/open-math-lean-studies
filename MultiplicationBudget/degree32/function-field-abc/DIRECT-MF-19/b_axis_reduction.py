"""Additional checks in characteristic 65521 for B-AXIS-REDUCTION.md.
Run after b_angle_even.py and b_angle_q.py.
"""

import b_angle_even as ev
import b_angle_q as qq
import b_angles as ang
import sympy as s
from b_angle_escape import Psi, b, r, x, z
from b_angle_even import unit

pr = 65521


def bounded():
    top_minus = []
    for p in qq.F:
        coeffs = qq.split(p.subs(qq.o, -18))
        top_minus.append(coeffs[max(coeffs)])
    for sub in ({qq.u: 1}, {qq.u: 0, qq.w: 1}):
        unit(
            [p.subs(sub) for p in top_minus],
            [q for q in [qq.s, qq.v, qq.e, qq.d, qq.t, qq.w, qq.u] if q not in sub],
        )
    u, v, w, t, d, e, m = ev.u, ev.v, ev.w, ev.t, ev.d, ev.e, ev.s
    U, R = ev.Fbase[1], ev.Fbase[4]
    cols = (u, v, w, m, t)
    unit([*[U.diff(i) for i in cols], R + 3 * (u + 1) * U], cols)
    Z, zz, l = s.symbols("Z zz l")
    pe = 1 - Z + u * Z**2 + v * Z**3 + w * Z**4 + m * Z**5 + t * Z**6
    C = (
        s.series((1 - 3 * Z + zz * Z**2) ** 3 / pe**3, Z, 0, 7)
        .removeO()
        .expand()
        .coeff(Z, 6)
        / 3
    )
    P = R + zz * U + l * C
    sub = {v: 2 * u + s.Rational(1, 3)}
    lsol = P.diff(t).subs(sub) + l
    equations = [
        f.subs(sub).subs(l, lsol)
        for f in [*[P.diff(i) for i in (u, v, w, m, zz)], P + 2 * l * C]
    ]
    unit(equations, (t, m, w, zz, u))
    unit([f.subs({qq.o: -18, qq.v: -1}) for f in qq.F], (t, e, m, w, d, u))
    print("physical affine supplementary ranks PASS", flush=True)


def arithmetic():
    zz, bb, ll = ang.z, ang.b0, ang.C
    gg = s.cancel(ang.g[0] + ll * ang.g[1])
    cubic = -10 + 18 * ll + 12 * zz - 9 * ll**2 - 9 * zz * ll + ll**3 - 3 * bb
    ff = [*(ang.M * s.Matrix([1, ll])), cubic, gg]
    assert s.groebner(ff, zz, bb, ll, modulus=65521, order="grevlex").contains(
        s.Integer(1)
    )
    u, v, w, t, _d, _e, m = ev.u, ev.v, ev.w, ev.t, ev.d, ev.e, ev.s
    U, R = ev.Fbase[1], ev.Fbase[4]
    v0 = 2 * u + s.Rational(1, 3)
    w0 = -u * u + 3 * u + s.Rational(2, 3)
    sub = {m: s.solve(U.diff(t), m)[0].subs({v: v0, w: w0}), w: w0, v: v0, t: 0}
    r0 = 3 * u + 3
    K = s.expand(R.diff(t).subs(sub)) / 3
    phi = s.expand(
        ((R + r0 * U).diff(w) - 3 * (R + r0 * U).diff(m)).subs(sub)
        + K * (4 * u - 3 * r0 - 1 - 15)
    )
    o1 = s.cancel(-198 - 40 * phi / (2 * K))
    proj = s.cancel(ev.W6.subs({**sub, ev.m: 0, ev.o: o1}) + 3 * K)
    A = s.Poly(30 * u * u - 50 * u - 3, u, modulus=pr)
    for v0 in proj.as_numer_denom():
        assert A.gcd(s.Poly(v0, u, modulus=pr)).degree() == 0
    assert -6468 % pr and 3254374400 % pr and 55 % pr
    L = s.symbols("L")
    num = 27 * L**5 + 144 * L**4 - 180 * L**3 - 720 * L**2 + 5600 * L + 12800
    den = 60 * (L + 4) ** 2
    pnum = -9 * L**5 - 45 * L**4 + 180 * L**3 + 1260 * L**2 + 1360 * L - 800
    pden = 15 * L * (L + 4) ** 2
    ell = (
        11907 * L**11
        + 304560 * L**10
        + 3135672 * L**9
        + 16344720 * L**8
        + 44285040 * L**7
        + 71184960 * L**6
        + 261469440 * L**5
        + 1475980800 * L**4
        + 4515916800 * L**3
        + 7244800000 * L**2
        + 5869568000 * L
        + 1884160000
    )
    assert (
        s.Poly(ell, L, modulus=pr)
        .gcd(s.Poly(num * pden - 5 * pnum * den, L, modulus=pr))
        .degree()
        == 0
    )
    assert num.subs(L, -4) % pr
    print("compact extra and q-axis compatibility PASS", flush=True)


y, j, v, d = s.symbols("y j v d")
beta = s.Rational(8, 5)
M = s.Matrix(
    [
        [
            2 * (-3 * b * z + 6 * b + 6 * z**2 - 10 * z + 3),
            -6 * b - 3 * z**2 + 12 * z - 5,
        ],
        [-6 * b - 3 * z**2 + 12 * z - 5, 2 * (b - 3 * z + 2)],
    ]
)
g = s.Matrix([4 * b + z**3 - 5 * z + 2, -3 * b + 4 * z - 2])
R0 = 2 * b - 2 * z + s.Rational(6, 7)
HH = (3 * z - 2) * b + z**3 - 4 * z**2 + 3 * z - s.Rational(4, 7)
L = b**2 + (4 - 6 * z) * b - z**3 + 6 * z**2 - 5 * z + 1
psi = 256 * Psi - L
U = s.Matrix([x, r])
V0 = s.Matrix([y, j])
H0 = HH + beta * (R0 + g.dot(U + V0) + U.dot(M * V0))
p = H0 + v * L + d * psi
eqs = [
    7 * H0 + 6 * v * L + 6 * d * psi,
    *[p.diff(i) for i in (z, b, x, r, y, j)],
    6 * beta * x * y + 6 * v - 3 - 2 * v**2 + d * (20 * (v - 1) - 24 * x),
]
f0 = -8 * v**3 + 20 * v**2 - 18 * v + 5
fx = f0 + (-4 * v**2 - 6 * v + 6 * z + 6) * x + 2 * v * r
fy = f0 + (-4 * v**2 - 6 * v + 6 * z + 6) * y + 2 * v * j
G = beta * (x * fy - y * fx) + d * (
    x * (336 * v**2 - 456 * v - 768 * x**2 - 24 * z + 216) + 4 * fx
)


def mixed():
    unit([*eqs, G], (r, j, x, y, b, z, v, d))
    a = s.symbols("a")

    def lift(f, n):
        return s.expand(
            sum(
                co
                * a ** (n - i - 2 * k - 2 * m - 3 * t - ell - 2 * h)
                * x**i
                * r**k
                * z**m
                * b**t
                * y**ell
                * j**h
                for (i, k, m, t, ell, h), co in s.Poly(f, x, r, z, b, y, j).terms()
            )
        )

    ff = lift(H0, 7) + v * lift(L, 6) + d * lift(psi, 6)
    eq0 = [ff.diff(i).subs({a: 0, z: 1}) for i in (a, z, b, x, r, y, j)]
    unit(
        [*eq0, 6 * beta * x * y - 2 * v**2 + d * (20 * v - 24 * x)],
        (r, j, x, y, b, v, d),
    )
    print("mixed regular and flat PASS")


if __name__ == "__main__":
    bounded()
    arithmetic()
    mixed()
