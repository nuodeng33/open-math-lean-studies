"""Sextic equation in the C chart. See QUARTIC-COVER.md."""

import math
from fractions import Fraction as Fr
from functools import lru_cache

import numpy as np
import sympy as s
from flint import fmpz_mat
from quartic_cells import check, cover, parameters, simple, sq

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")

t, d, e, c, f, g, q, n, k, a, v, j, b, r, p, m, w, u = s.symbols(
    "t d e c f g q n k a v j b r p m w u"
)
D = t**2 + d * t + e
M = t**3 + c * t**2 + f * t + g
N = q * t**2 + n * t + k
V = v * t + j
Y = D * (M**2 - N**2 + a * D + V) + b * M
U = M**2 - N**2 + 2 * a * D + V - 2 * q * D * N + (t + r) * (2 * D * M + b)
so = {}
for i, x in [(7, c), (6, f), (5, g), (4, a), (3, v), (2, j)]:
    aa = s.Poly(Y, t).nth(i).subs(so).expand()
    assert aa.diff(x) in (1, 2)
    so[x] = s.factor(-aa.subs(x, 0) / aa.diff(x))
    assert s.expand(aa.subs(x, so[x])) == 0
u0 = [s.factor(s.Poly(U, t).nth(i).subs(so).expand()) for i in range(7)]
so[r] = s.solve(u0[5] - p, r)[0]

u1 = [s.factor(y.subs(so)) for y in u0]

assert so[r] == p / 2 and u1[6] == 3
assert s.expand(u1[4] - (3 * d**2 + 2 * d * p - 4 * q**2) / 4) == 0
assert s.expand(u1[3]).diff(e) == (3 * d + p) / 2
assert s.expand(u1[0] - e * u1[2]).diff(b) == (3 * d + p) / 2
assert s.Poly(u1[2], n).LC() == 1
assert not any(h.has(k) for h in u1)

yy = s.expand(M.subs(so))
hh = s.expand((M**2 - N**2 + a * D + V).subs(so))
WW = s.expand(hh + D * (a.subs(so) - 2 * q * N))
PP = s.expand(2 * D * yy + b)
rr = [WW, t * WW, PP, t * PP, t**2 * PP, -2 * D * N, D]
lin = s.Matrix([[s.expand(vv).coeff(t, i) for vv in rr] for i in range(1, 8)])
jj = s.factor(lin.det(method="domain-ge"))
dx = u1[1] - d * u1[2]
be = s.solve(u1[0] - e * u1[2], b)[0]
e0 = s.solve(u1[3] - w, e)[0]
q2 = (3 * d**2 + 2 * d * p - 4 * m) / 4
R = s.factor(dx.subs(e, e0).subs(q**2, q2))
E = s.factor(e0.subs(q**2, q2))
Disc = s.factor(s.discriminant(u1[2], n).subs(e, e0).subs(q**2, q2))

t0 = s.Symbol("T")
j_r = s.rem(jj, u1[2], n)

assert not jj.has(k)
Z = s.expand(dx).subs(q**2, t0)
assert set(Z.free_symbols) <= {p, d, e, t0}
L = 3 * d + p
F = s.cancel(-4 * L * R)
S = s.cancel(4 * L**2 * Disc)
assert s.degree(F, d) == 6 and s.Poly(F, d).LC() == -19
polys = [s.Poly(v, d, p, m, w, domain=s.ZZ) for v in [F, 4 * q2, S, L]]

# After solving the quadratic there are two real choices for n.
# If both determinants vanish, rescale to d=1. Eliminate e and t0=q^2.
J1, J0 = [
    s.factor(h.subs(b, be).subs(q**2, t0))
    for h in (s.factor(j_r.coeff(n)), s.factor(j_r.subs(n, 0) / q))
]
assert s.cancel(j_r.subs(b, be) - (n * J1 + q * J0).subs(t0, q**2)) == 0


def exception_data():
    generators = []
    for v in [Z, J1, J0]:
        num, den = s.fraction(s.cancel(v))
        assert s.cancel(L / den).is_polynomial(p, d)
        assert (
            len(
                {
                    i + 2 * j + k + 2 * h
                    for (i, j, k, h), _ in s.Poly(num, d, e, p, t0).terms()
                }
            )
            == 1
        )
        generators.append(num.subs(d, 1))
    gb = s.groebner(generators, t0, e, p, order="grevlex")
    assert gb.is_zero_dimensional
    lex = gb.fglm("lex")
    f = lex[-1]
    assert f.free_symbols == {p} and s.degree(f, p) == 31
    assert s.gcd(f, s.diff(f, p)) == 1
    assert s.diff(lex[0], t0).is_number and s.diff(lex[0], t0) != 0
    sol = s.cancel(-lex[0].subs(t0, 0) / lex[0].diff(t0))
    assert sol.free_symbols == {p}
    # Verify membership in the computed grevlex basis as a further check.
    assert not gb.reduce(f)[1] and not gb.reduce(lex[0])[1]
    tf = s.Poly(sol, p)
    bad = []
    intervals = s.intervals(f, eps=s.Rational(1, 10**90))
    assert len(intervals) == 13
    for (a0, b0), mult in intervals:
        assert mult == 1 and not (a0 <= 0 <= b0)
        if a0 == b0 == -3:
            continue  # L=0, separately excluded
        tlo = thi = s.S.Zero
        for coeff in tf.all_coeffs():
            prod = [x * y for x in (a0, b0) for y in (tlo, thi)]
            tlo, thi = min(prod) + coeff, max(prod) + coeff
        if thi < 0:
            continue
        assert tlo > 0
        low = s.Rational(3, 4) + a0 / 2 - thi
        high = s.Rational(3, 4) + b0 / 2 - tlo

        def enclose(a, b):
            return Fr(int(s.floor(a * 10**7)), 10**7), Fr(
                int(s.ceiling(b * 10**7)), 10**7
            )

        bad.append((enclose(a0, b0), enclose(low, high)))
    assert len(bad) == 9
    return bad


bad = exception_data()
# The approximate roots below only propose rational intervals.
# Verification does not depend on the accuracy or completeness of these roots.
U = s.lambdify((p, m, w), s.Poly(F, d).all_coeffs())
DS = s.lambdify((d, p, m, w), S)
Q2 = s.lambdify((d, p, m, w), q2)


def valid(P, M, W):
    roots = []
    for v in np.roots(U(P, M, W)):
        z = float(v.real)
        if (
            abs(v.imag) < 1e-6
            and abs(3 * z + P) > 1e-6
            and min(DS(z, P, M, W) / (4 * (3 * z + P) ** 2), Q2(z, P, M, W)) > 1e-9
        ):
            roots.append(z)
    return sorted(roots)


@lru_cache(None)
def table(face, i):
    a, b, c = [(1, 3, 2, -1), (2, 3, 1, 1), (1, 2, 3, 1)][face][:3]
    sg = [-1, 1, 1][face]
    f = polys[i]
    n, m, k = [int(f.degree(f.gens[j])) for j in (0, a, b)]
    mat = [fmpz_mat(m + 1, k + 1) for _ in range(n + 1)]
    for e, v in f.terms():
        mat[e[0]][e[a], e[b]] += int(v) * sg ** e[c]
    return mat


def rootlist(face, x, y):
    p, m, w = [(x, -1, y), (1, x, y), (x, y, 1)][face]
    return [float(z) for z in valid(float(p), float(m), float(w))]


def center(x):
    return sum(x) / 2


def boxes(face, x, y):
    roots = rootlist(face, center(x), center(y))
    if not roots:
        return []
    sr = [rootlist(face, a, b) for a in x for b in y]
    if not all(sr):
        return []
    out = []
    for rt in roots:
        cl = [min(s, key=lambda v: abs(rt - v)) for s in sr] + [rt]
        a, b = min(cl), max(cl)
        for t in (1 / 32, 1 / 2, 2, 5):
            h = max(
                1 / 2**23,
                (b - a) * t,
                float(x[1] - x[0]) ** 2 * t * 2 + float(y[1] - y[0]) ** 2 * t * 2,
            )
            out.append(
                (
                    Fr(math.floor((a - h) * 2**25), 2**25),
                    Fr(math.ceil((b + h) * 2**25), 2**25),
                )
            )
    return out


def safe(face, x, y, dr):
    if dr[0] * dr[1] <= 0:
        return False
    px, mx = [(x, (-1, -1)), ((1, 1), x), (x, y)][face]

    d2 = tuple(k**2 for k in dr)

    def separate(crit, axis, rng):
        values = [a * b for a in crit for b in axis]
        return min(values) > rng[1] or max(values) < rng[0]

    for v, k0 in bad:
        if not (separate(v, dr, px) or separate(k0, d2, mx)):
            return False
    return True


def proof(face, x, y):
    drlist = boxes(face, x, y)
    if not drlist:
        return None
    a = {}

    def get(k):
        if k not in a:
            a[k] = parameters(table(face, k), x, y)
        return a[k]

    for dr in drlist:
        if not simple(get(0), dr):
            continue
        if not check(get(3), dr) or check(get(1), dr) != 1 or check(get(2), dr) != 1:
            continue
        if not safe(face, x, y, dr):
            continue
        return dr
    return None


faces = [
    (sq(0, 1), sq(-1, 1)),
    (sq(-1, Fr(1, 8)), sq(-1, 1)),
    (sq(-2, 2), sq(-1, Fr(1, 2))),
]


def alt(face, x, y):
    if face == 0:
        a, b = x
        mx = Fr(
            5 if a < Fr(1, 4) else 9 if a < Fr(1, 2) else 12 if a < Fr(3, 4) else 15,
            100,
        )
        return y[0] - b / 2 >= -Fr(4, 25) and y[1] - a / 2 <= mx
    if face == 1 and x[1] <= -Fr(1, 4):
        v = -x[1]
        return (
            max(0, -x[0] / 2 - y[0]) ** 2 <= Fr(16, 625) * v**3
            and max(0, y[1] + x[1] / 2) ** 2 <= Fr(81, 2500) * v**3
        )
    return False


if __name__ == "__main__":
    for face, (rx, ry) in enumerate(faces):

        def verify(x, y, face=face):
            return alt(face, x, y) or proof(face, x, y) is not None

        print("C or negative B, face", face, cover(rx, ry, verify, 12), flush=True)
