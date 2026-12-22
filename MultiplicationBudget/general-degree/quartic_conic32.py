"""Exact checks for the two six-product limits near quartic compositions."""

import sympy as s

if not __debug__:
    raise RuntimeError("Enable assertions.")


# B. Use Qn=2q on the conic, and Q for the monic quotient.
t, A, B, C, d, e, r, p, m, w, u, v, z = s.symbols("t A B C d e r p m w u v z")
a6, a5, a4, a3, a2 = s.symbols("a6 a5 a4 a3 a2")
H = t**8 + a6 * t**6 + a5 * t**5 + a4 * t**4 + a3 * t**3 + a2 * t**2
D = t**2 + d * t + e
P = t**3 + A * t**2 + B * t + C
Q = s.div(H, P, t)[0]
beta = a2 - s.expand(P * Q).coeff(t, 2)
W = s.div(Q, D, t)[0]
q = A + d / 2
U = s.expand(P * (W + (t + r - 2 * q) * D) + (t + r) * Q + beta)
U = s.Poly(
    s.expand(U.subs(r, A + (d + p) / 2))
    - 3 * t**6
    - p * t**5
    - m * t**4
    - w * t**3
    - u * t**2
    - v * t
    - z,
    t,
)
Qn = s.symbols("Q")
L = 3 * d + p
M = m - 2 * a6
Qt = 3 * d**2 + 2 * d * p - 4 * M


def subQ(expr):
    return s.rem(s.expand(expr.subs(A, (Qn - d) / 2)), Qn**2 - Qt, Qn)


def op(j):
    return subQ(U.nth(j))


T = [op(i) for i in range(7)]
assert T[6] == T[5] == T[4] == 0
assert T[3].diff(e) == L / 2
LE = -2 * T[3].subs(e, 0)


def sube(expr):
    return s.expand(expr.subs(e, 0) + s.cancel(expr.diff(e) / L) * LE)


T2, T1, T0 = map(sube, [T[2], T[1], T[0]])
assert T2.diff(C) == -Qn
assert T1.diff(C, 2) == 0 and T0.diff(C, 2) == 0 and all(v0.diff(e, 2) == 0 for v0 in T)
assert s.cancel(T1.diff(C) / Qn).is_polynomial(Qn)
QC = s.expand(T2.subs(C, 0))
f = subQ(T1.subs(C, 0) + s.cancel(T1.diff(C) / Qn) * QC)
g = subQ(Qn * T0.subs(C, 0) + T0.diff(C) * QC)
F = s.Poly(f, B)
G = s.Poly(g, B)
A1, B1, C1 = F.all_coeffs()
A2, B2, C2, D2 = G.all_coeffs()
H1 = subQ((B1**2 - A1 * C1) * A2 - A1 * B1 * B2 + A1**2 * C2)
disc = subQ(B1**2 - 4 * A1 * C1)

assert A1 == L / 2 and A2 == -Qn and not disc.has(Qn)
assert s.expand(B1.diff(w) - 1) == 0
turn = {Qn: 0, m: 2 * a6 + d * (3 * d + 2 * p) / 4}
assert s.expand(B2.subs(turn)) == 0
assert s.expand(C2.diff(u).subs(turn) + L) == 0
assert (
    s.expand(
        C2.subs(turn).subs({a6: 0, a5: 0, a4: 0, a3: 0, a2: 0})
        + L * (d**4 + 8 * d * w + 16 * u) / 16
    )
    == 0
)
assert not QC.has(C)
assert s.expand(f.diff(v) + 1) == 0 and s.expand(g.diff(z) + Qn) == 0
assert not f.has(z) and not g.has(v)
Even = s.cancel(-8 * H1.subs(Qn, 0) / L**3)
assert Even.is_polynomial(d)
assert not Even.has(v, z)
assert s.expand(disc.diff(v) - 2 * L) == 0

# C. The square-root sign is already chosen by Qn.

M, N, n, a, v1, j, b, c, f1, g1 = s.symbols("M N n a v1 j b c f1 g1")
M = t**3 + c * t**2 + f1 * t + g1
N = Qn * t**2 / 2 + n * t
V = v1 * t + j
Y = D * (M**2 - N**2 + a * D + V) + b * M
U = M**2 - N**2 + 2 * a * D + V - Qn * D * N + (t + p / 2) * (2 * D * M + b)
Y2 = s.Poly(Y - H, t)
U2 = s.Poly(U, t)
so = {}
for i, x in [(7, c), (6, f1), (5, g1), (4, a), (3, v1), (2, j)]:
    aa = Y2.nth(i).subs(so).expand()
    so[x] = s.factor(-aa.subs(x, 0) / aa.diff(x))
yy = [s.factor(U2.nth(i).subs(so)) for i in range(7)]
e0 = subQ(s.solve(yy[3] - w, e)[0] * L) / L
yy = [subQ(s.cancel(y.subs(e, e0) * L**2)) / L**2 for y in yy]
D0 = s.factor(subQ(s.cancel(s.discriminant(yy[2] - u, n) * L**2)))
FE = subQ(s.cancel(-4 * L * (yy[1] - d * (yy[2] - u) - v)))

assert s.cancel(e0 * L - LE) == 0
assert (
    s.cancel(yy[6] - 3) == 0
    and s.cancel(yy[5] - p) == 0
    and s.cancel(yy[4] - m) == 0
    and s.cancel(yy[3] - w) == 0
)
assert not FE.has(Qn, n, b, z)
assert s.factor(FE + 8 * H1.diff(Qn)) == 0
assert s.factor(D0 - 4 * disc + 2 * FE) == 0
assert s.expand(FE.diff(v) - 4 * L) == 0
assert s.expand(FE).coeff(w, 2) == 8
assert s.Poly(FE, d).degree() == 6 and s.Poly(FE, d).LC() == -19
assert not yy[2].has(b) and s.Poly(yy[2], n).LC() == 1
assert s.cancel((yy[0] - e0 * yy[2]).diff(b) - L / 2) == 0
print("Both conic reductions, the C sextic and the two discriminant identities passed.")


def transverse(cols):
    return s.Matrix(
        [[s.expand(h).coeff(t, i) for h in cols] for i in range(1, 8)]
    ).det()


def b_det(av, bv, cv, dv, ev):
    sub = {A: av, B: bv, C: cv, d: dv, e: ev, a2: 0, a3: 0, a4: 0, a5: 0, a6: 0}
    P0, D0, Q0, W0, be = [h.subs(sub) for h in (P, D, Q, W, beta)]
    T = P0 * W0 + be + q.subs(sub) * (Q0 - D0 * P0)
    G0 = Q0 + D0 * P0
    return transverse([T, t * T, G0, t * G0, t**2 * G0, Q0 - D0 * P0, P0])


def c_det():
    sub = {d: 1, e: 1, n: 1, Qn: 2, b: 1, a2: 0, a3: 0, a4: 0, a5: 0, a6: 0}
    d0, m0, n0, ga, v0 = [h.subs(so).subs(sub) for h in [D, M, N, a, V]]
    T = m0**2 - n0**2 + 2 * ga * d0 + v0 - 2 * d0 * n0
    G0 = 2 * d0 * m0 + 1
    return transverse([T, t * T, G0, t * G0, t**2 * G0, -2 * d0 * n0, d0])


assert b_det(1, 1, 1, 1, 1) == 352
assert c_det() == s.Rational(167, 2)
print("Transverse determinants:", 352, s.Rational(167, 2))
zero = dict.fromkeys([a2, a3, a4, a5, a6, p, m, w, u, v, z], 0)
for sign in [-1, 1]:
    root = sign * s.sqrt(3)
    sub = {**zero, d: 1, Qn: root}
    rr = s.resultant(f.subs(sub), g.subs(sub), B)
    assert s.expand(256 * rr + 465 - 266 * root) == 0
    assert disc.subs(sub) == s.Rational(7, 16)
    assert s.expand(8 * H1.subs(sub) + 54 - 19 * root) == 0
assert 465**2 > 3 * 266**2
print("Leading resultants and the order of the two B roots passed.")


sample = {**zero, p: -1, m: 100, w: 1, u: 51, v: 50}
h = Qt.subs(sample)
ell = L.subs(sample)
fc = s.Poly(FE.subs(sample), d)
assert fc.degree() == 6
bounds = fc.intervals(eps=s.Rational(1, 10**8))
assert len(bounds) == 6 and all(
    r == 1 and h.subs(d, x) < 0 and h.subs(d, y) < 0 for (x, y), r in bounds
)
print("C has six real sextic roots, all with Q squared negative.")


def mod13(expr):
    y = s.Rational(expr)
    return int(y.p) * pow(int(y.q), -1, 13) % 13


def norm(z0, labels=sample):
    sub = {**labels, z: z0}
    rs = s.Poly(s.resultant(f.subs(sub), g.subs(sub), B), Qn)
    r0, r1 = [
        sum(t * h ** (k[0] // 2) for k, t in rs.terms() if k[0] % 2 == s0)
        for s0 in [0, 1]
    ]
    n0 = s.Poly(r0**2 - h * r1**2, d)
    assert n0.degree() == 34 and n0.gcd(n0.diff()).degree() == 0
    assert n0.gcd(s.Poly(ell * h * r1, d)).degree() == 0
    if z0 == s.Rational(1, 8):
        assert mod13(r1.subs(d, 10)) != 0
    return n0


assert h.subs(d, s.Rational(1, 3)) < 0
other = {**sample, u: 0, v: 1}
assert not norm(1, other).intervals()
fc2 = s.Poly(FE.subs(other), d)
assert fc2.degree() == 6 and fc2.gcd(fc2.diff()).degree() == 0
bounds = fc2.intervals(eps=s.Rational(1, 10**8))
assert all(h.subs(d, x) < 0 and h.subs(d, y) < 0 for (x, y), r in bounds)
print("u=0, v=z=1, no B norm root, real C roots with Q squared negative:", len(bounds))

for val in [20, 10000]:
    rr = norm(val)
    assert not rr.intervals()
    print("z =", val, "degree 34, no real roots.")
rt = s.Rational(1, 8)
pr = norm(rt)
assert pr.is_irreducible
bounds = pr.intervals(eps=s.Rational(1, 10**8))
assert len(bounds) == 4 and all(
    r == 1
    and h.subs(d, x) > 0
    and h.subs(d, y) > 0
    and ell.subs(d, x) * ell.subs(d, y) > 0
    for (x, y), r in bounds
)


sp = {**sample, z: rt, d: 10, Qn: 6, A: 11, B: 10, C: 2, e: 2}
assert all(
    mod13(y.subs(sp)) == 0
    for y in [Qn**2 - Qt, Qn - 2 * A - d, L * e - LE, Qn * C - QC, f, g]
)
assert mod13(pr.LC()) != 0 and mod13(pr.eval(10)) == 0
assert mod13(H1.subs(sp)) == 12 and mod13(b_det(11, 10, 2, 10, 2)) == 7
print(
    "z = 1/8, irreducible norm, four real roots, transverse determinant a unit at the test prime."
)


def a_test():
    # Direct first derivative of the two transverse pairs at j=1/2, g=0.
    # Keep one of the two lower layers at a time.
    # Coefficients at X^3 in a scaled quartic block are in row 3.
    # The polynomial ring is Q[z,h][t,y]/(y^4,h^2).
    h, y = s.symbols("h y")

    def trunc(expr):
        return s.rem(s.rem(s.expand(expr), y**4, y), h**2, h)

    def quotient(ex, den):
        a = trunc(ex)
        n = s.degree(den, t)
        b = 0
        while a and s.degree(a, t) >= n:
            r = s.LC(a, t) * t ** (s.degree(a, t) - n)
            a = trunc(a - r * den)
            b += r
        return b, a

    def coeff(ex, i):
        return s.expand(ex).coeff(t, i // 4).coeff(y, i % 4)

    def free(ex):
        return ex - sum(
            t ** (i // 4) * y ** (i % 4) * coeff(ex, i) for i in (0, 1, 2, 4)
        )

    S0 = t**4 + y**3 * (3 * t**2 - t + 100) / 2
    R = y**3 * (t**3 + 51 * t**2 + 50 * t + z)
    for layer in (1, 2):
        cols = []
        for F, V in ((h, 0), (0, h)):
            Z0 = t - F * y**layer
            D = free(quotient(S0, Z0)[0])
            M2, rem = quotient(S0, trunc(Z0**2))
            M2 = free(M2)
            T0 = coeff(quotient(S0, trunc(Z0**3))[1], 11)
            m0 = -(T0 + coeff(rem, 7) + 1) / 2
            assert m0 == -1
            P0 = D + M2 / 2 + V * y**layer * t + m0 * y**3
            Q0, rem = quotient(P0**2, S0)
            X0 = P0 + (F - coeff(rem, 12 + layer)) * y**layer / 2
            phi = Q0 / 2 - s.Rational(1, 8)
            res = trunc(R - 2 * S0 * phi - phi**2 + X0**2)
            r12 = coeff(res, 12)
            pi = trunc(res - r12 * D)
            r0 = trunc(pi - M2 * coeff(pi, 8) - r12 * (V * y**layer * t + m0 * y**3))
            # The W,A determinant uses the appropriate transverse row.
            e0 = coeff(pi, 8 + layer)
            e1 = trunc(V * coeff(r0, 3) - m0 * coeff(r0, 4 + layer))
            cols.append([s.expand(row).coeff(h) for row in [e0, e1]])
        matrix = s.Matrix(cols).T
        assert matrix == s.Matrix([[-2, -s.Rational(3, 2)], [-1, z - s.Rational(7, 8)]])
    j0, g0, t0 = s.symbols("j0 g0 t0")
    yy = -t0 / 2
    zz = 50 * t0**2
    ww = t0**3
    m0 = -(ww + yy + 3 * j0) / 2
    pivot = s.Matrix(
        [
            51 * t0**4
            - (ww + yy) * j0
            - zz
            - s.Rational(3, 2) * (j0**2 + s.Rational(1, 4)),
            50 * t0**5
            - (ww + yy + 3 * j0) * g0
            - yy * (j0**2 - s.Rational(1, 4))
            - 2 * zz * j0,
            -m0 * (g0**2 - (2 * j0**2 + 1) * g0 - j0**2 / 2 + s.Rational(1, 8)),
        ]
    )
    pt = {j0: s.Rational(1, 2), g0: 0, t0: 1}
    assert pivot.subs(pt) == s.zeros(3, 1)
    assert pivot.jacobian([j0, g0, t0]).subs(pt).det() == s.Rational(236523, 16)
    print(
        "A has third block determinant 236523/16 and two transverse determinants 1/4 - 2*z."
    )


a_test()
