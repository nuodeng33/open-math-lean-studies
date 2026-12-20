"""Companion B branch for small m=-1 directions. See QUARTIC-COVER.md."""

import math
from fractions import Fraction as Fr

import numpy as np
import sympy as s
from flint import fmpz_mat, fmpz_mpoly_ctx
from quartic_cells import check, cover, parameters, simple, sq

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")

t, A, B, C, d, e, r, p, q, u, w = s.symbols("t A B C d e r p q u w")
a = A
P = t**3 + A * t**2 + B * t + C
D = t**2 + d * t + e
Q = s.div(t**8, P, t)[0]
be = -s.expand(P * Q).coeff(t, 2)
W = s.div(Q, D, t)[0]
V = s.expand(Q - D * W)
M = (P + W) / 2
N = (P - W) / 2
qs = A + d / 2
K = s.expand(W + (t + r - 2 * qs) * D)
U = s.Poly(s.expand(P * K + (t + r) * Q + be), t)


def get(i):
    return U.nth(i)


sub = {A: q - d / 2, r: q + p / 2}
rows = [s.expand(get(i).subs(sub)) for i in range(7)]
L = (3 * d + p) / 2
K = rows[3]
E0 = (w - K.subs(e, 0)) / L
h = s.expand(rows[2].subs(e, 0)).coeff(C)
C0 = s.factor((rows[2].subs(C, 0).subs(e, E0)) / (-h))
fs = [s.factor(i.subs(C, C0).subs(e, E0)) for i in rows[:2]]
g0, f0 = fs


assert rows[5] == p and rows[6] == 3
assert s.expand(rows[4] - ((3 * d**2 + 2 * d * p) / 4 - q**2)) == 0
assert h == -2 * q and rows[2].diff(C) == h and rows[3].diff(e) == L
assert s.degree(f0, B) == 2 and s.Poly(f0, B).LC() == L
assert s.degree(g0, B) == 3 and s.Poly(g0, B).LC() == -1
T = P * W + be + qs * (Q - D * P)
cols = [T, t * T, Q + D * P, t * (Q + D * P), t * t * (Q + D * P), Q - D * P, P]
lin = s.Matrix([[s.expand(j).coeff(t, i) for j in cols] for i in range(1, 8)])

cm = fmpz_mpoly_ctx.get(("d", "q", "p", "w", "B"))
D_, Q_, P_, W_, B_ = cm.gens()


def cv(v, args=(d, q, p, w, B)):
    return cm.from_dict(
        {
            tuple(map(int, z)): int(u)
            for z, u in s.Poly(s.cancel(v), *args, domain=s.ZZ).terms()
        }
    )


F = cv(f0 * 8)
G = cv(g0 * q * 128)
print("sizes", len(F), len(G))


def co(poly, k):
    return cm.from_dict({e[:-1] + (0,): w for e, w in poly.terms() if e[-1] == k})


def pm(poly, div):
    n = int(div.degrees()[-1])
    m = int(poly.degrees()[-1])
    lc = co(div, n)
    for i in range(m, n - 1, -1):
        poly = poly * lc - co(poly, i) * B_ ** (i - n) * div
    return poly


L = 3 * D_ + P_
qr = pm(G, F)
u0, v0 = co(qr, 1), co(qr, 0)
assert qr == u0 * B_ + v0
R = F.resultant(G, 4) // (2 * Q_ - D_)
assert R * (2 * Q_ - D_) == F.resultant(G, 4)
print("R", len(R), R.degrees(), R.content())
J = lin.det(method="domain-ge") / 16
c1 = cv(C0 * q * 32)
e1 = cv(E0 * (3 * d + p) * 4)
h = cm.constant(0)
for (i, j, k, l0, l1), v in s.Poly(J, d, A, B, C, e).terms():
    assert l1 <= 1 and l0 <= 2 and j <= 11 and v.is_Integer
    h += (
        int(v)
        * D_**i
        * (2 * Q_ - D_) ** j
        * B_**k
        * c1**l0
        * e1**l1
        * (32 * Q_) ** (2 - l0)
        * (4 * L) ** (1 - l1)
        * 2 ** (11 - j)
    )
print("h", len(h), h.degrees())
j1 = pm(h, F)
assert int(j1.degrees()[-1]) <= 1
j2 = co(j1, 0) * u0 - co(j1, 1) * v0
print("j2", len(j2), j2.degrees())


def clean(f):
    f = f // f.content()
    for g in (
        L,
        2 * Q_ - D_,
        Q_,
    ):
        while f % g == 0:
            f = f // g
    return f


JJ = clean(j2)
print("JJ", len(JJ), JJ.degrees())
kt = fmpz_mpoly_ctx.get(("t", "p", "w"))
x, y, z = kt.gens()
den = 3 - 4 * x * x
dd = -8 * x - 2 * y
qq = -3 - 4 * x * x - 2 * x * y
assert qq == -den + x * dd
assert 4 * qq**2 == 3 * dd**2 + 2 * y * dd * den + 4 * den**2


def lim(h):
    tot = max(i + j for (i, j, k, l0, l1), v in h.terms())
    assert h.degrees()[4] == 0
    v = sum(
        v * dd**i * qq**j * y**k * z**l0 * den ** (tot - i - j)
        for (i, j, k, l0, l1), v in h.terms()
    )
    while v % den == 0:
        v = v // den
    tx = v // v.content()
    print("lim", len(tx), tx.degrees(), flush=True)
    return tx


basis = [lim(v) for v in (R, u0, JJ, L, 2 * Q_ - D_, Q_)]


def skew(f):
    assert f.degrees()[2] <= 6
    return sum(
        a * 2 ** (6 - k) * x**i * y**j * (y + 2 * z) ** k for (i, j, k), a in f.terms()
    )


def polmat(f):
    n, m, k = map(int, f.degrees())
    a = [fmpz_mat(m + 1, k + 1) for _ in range(n + 1)]
    for (i, j, l), v in f.terms():
        a[i][j, l] = v
    return a


ht = [polmat(skew(f)) for f in basis]


def choose(ff):
    # Only propose intervals. The witness for each returned box is entirely rational.
    def roots(i):
        rr = np.roots([float(row[i]) for row in ff.tolist()[::-1]])
        return [q.real for q in rr if q.imag == 0 and 0 < q.real < 0.6]

    stride = ht[0][0].ncols()
    ss = [roots(k) for k in (0, stride - 1, -stride, -1)]
    if not all(ss):
        return []
    tt = [max(g) for g in ss]
    low, high = min(tt), max(tt)
    return [
        sq(
            Fr(math.floor((low - mx) * 2000), 2000),
            Fr(math.ceil((high + mx) * 2000), 2000),
        )
        for mx in [0.0005, 0.005, 0.02]
    ]


def verify(px, zy):
    ff = parameters(ht[0], px, zy)
    for interval in choose(ff):
        if interval[0] <= 0 or interval[1] >= Fr(3, 4):
            continue
        if not simple(ff, interval):
            continue
        if all(check(parameters(ht[j], px, zy), interval) for j in (3, 4, 5, 1, 2)):
            return True
    return False


if __name__ == "__main__":
    limits = [(0, 2, 5), (2, 4, 9), (4, 6, 12), (6, 8, 15), (8, 16, 18)]
    for a, b, h in limits:
        rx = sq(Fr(a, 8), Fr(b, 8))
        ry = sq(Fr(-16, 100), Fr(h, 100))
        print("Negative B", rx, ry, cover(rx, ry, verify, 8), flush=True)
