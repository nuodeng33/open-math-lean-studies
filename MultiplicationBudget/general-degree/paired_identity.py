"""Rational identities in k and X=xi for DOUBLE-CROSSING.md."""

if not __debug__:
    raise RuntimeError("enable assertions")
import sympy as s

u, ell = s.symbols("u ell")
k = s.Symbol("k")
X = s.symbols("X")
r = (
    3
    * (8 * k * k - 8 * k + 1)
    * (32 * k * k - 16 * k + 1)
    / (32 * k * (6 * k - 1) * (2 * k - 1) ** 2)
)
a = -(64 * k**2 - 24 * k + 3) / (16 * k * (2 * k - 1) ** 2 * (6 * k - 1))
m = -(32 * k**2 - 15 * k + 2) / (2 * (2 * k - 1) ** 2 * (6 * k - 1))
z = -(4 * k - 1) / (2 * (2 * k - 1))
K = (z * z * X + m - 1) / (2 * a)
p2 = s.factor(K / (X - 1))
L2 = s.factor(X * p2)
pr = lambda q: s.factor(q.subs(ell, 0))
dr = lambda q: s.factor(s.diff(q, ell).subs(ell, 0))


def c(P, j):
    return s.expand(P).coeff(u, j)


M = u**4 + u**2 / 2 + ell * u + k + ell**2 / 2 - s.S.One / 8
J = u**3 + ell * u**2 + k * u + ell * (s.S.One / 2 - k)
P = M + J
Q = M - J
beta = -c(P * Q, 1)
om = -c(P * Q, 2)
mat = s.Matrix(
    [[c(u**j * f, i) for f in [Q, P] for j in range(3)] for i in range(1, 7)]
)
inv = mat.subs(ell, 0).inv()


def jet(R):
    return pr(R) + ell * dr(R)


def solve(R):
    rhs = s.Matrix([c(R, i) for i in range(1, 7)])
    v = (inv * rhs.subs(ell, 0)).applyfunc(s.factor)
    w = (inv * (rhs.diff(ell) - mat.diff(ell) * v).subs(ell, 0)).applyfunc(s.factor)
    vector = v + w * ell
    p1 = sum(vector[i] * u**i for i in range(3))
    q1 = sum(vector[i + 3] * u**i for i in range(3))
    w = jet(c(R - Q * p1 - P * q1, 0))
    return w, (p1 + q1) / 2, (p1 - q1) / 2, p1, q1


w2, m2, j2, P2, Q2 = solve(4 * u**6 - om)
ca = c(j2, 2)
gam = jet(w2 - beta * ca)
b0 = s.S.One / 2 - c(m2, 0)


def coeff(rhs):
    wv, mv, jv, pv, qv = solve(rhs)
    sv = c(jv, 2)
    bb = jet((wv - beta * sv) / gam)
    aa = jet(sv - ca * bb)
    je = jet(c(jv, 0) + (ell - c(j2, 0)) * bb - k * aa)
    me = jet(c(mv, 0) + b0 * bb - ell * aa)
    return [aa, bb, je, me, c(jv, 1), c(mv, 1), pv, qv]


B = coeff(4 * u**5)
D = coeff(-u * P2 * Q2)
ab, bb, jb, mb, j1b, m1b, pb, qb = B
ad, bd, jd, md, j1d, m1d, pd, qd = D
bl = dr(r * bb + bd)
ul = s.factor(K * bl - dr(r * mb + md))
assert dr(r * jb + jd) == 0
assert (
    pr(r * jb + jd) == 0
    and s.factor(pr(r * ab + ad) - a) == 0
    and s.factor(pr(r * m1b + m1d) - m) == 0
)
assert s.factor(1 - pr(c(j2, 1)) - z) == 0
assert pr(ca) == pr(c(m2, 1)) == 0
assert pr(bb) == pr(bd) == pr(mb) == pr(md) == pr(j1b) == pr(j1d) == 0
assert s.factor(gam + k * (8 * k * k + 4 * k - 1) / (4 * (2 * k - 1))) == 0
exp = (
    3
    * (16 * k * k - 4 * k + 1)
    * (64 * k**3 - 24 * k * k + 8 * k - 1)
    * ((128 * k**3 - 80 * k * k + 16 * k) * (X - 1) - X)
    / ((2 * k - 1) ** 2 * (8 * k * k + 4 * k - 1) ** 2 * (64 * k * k - 24 * k + 3))
)
assert s.factor(ul - exp) == 0
assert (
    s.factor(
        r
        - s.S.One / 3
        - (8 * k - 1)
        * (192 * k**3 - 296 * k * k + 112 * k - 9)
        / (96 * k * (2 * k - 1) ** 2 * (6 * k - 1))
    )
    == 0
)
ze = s.factor(2 * K * pr(ab) - pr(m1b))
W = {}
BS = {}
for tag, rs in zip(
    ["C", "E", "DB", "DD", "N"],
    [4 * u**4, -P2 * Q2, -u * (P2 * qb + pb * Q2), -u * (P2 * qd + pd * Q2), 4 * u**2],
):
    aq, bq, jq, mq, jt, mt, pq, qq = coeff(rs)
    assert pr(aq) == pr(jq) == pr(mt) == 0
    U = K * pr(bq) - pr(mq)
    V = z * pr(bq) + pr(jt)
    if tag == "E":
        U += 1 - z * z * X
    if tag == "DB":
        V += -(1 - z) * pr(ab) + z * ze / (2 * p2)
    if tag == "DD":
        V += -(1 - z) * pr(ad) - z * ze * r / (2 * p2)
    BS[tag] = pr(bq)
    W[tag] = s.Matrix([s.factor(U), s.factor(V)])


for tag in ["C", "E", "DB", "DD", "N"]:
    u0, v0 = W[tag]
    assert s.factor((BS[tag] - (2 * a if tag == "E" else 0)) * ul - bl * u0) == 0
    assert s.factor((u0 / ul).diff(X)) == 0
    assert s.Poly(s.cancel(v0 * K), X).degree() <= 2
    print(tag, "checked", flush=True)
print("PASS")
# Global simplifications used in section 10.
uc, vc = W["C"]
ub, vb = W["DB"]
ud, vd = W["DD"]
ue, ve = W["E"]
un, vn = W["N"]
E0 = 8 * k * k + 4 * k - 1
assert s.factor(mat.subs(ell, 0).det() + (2 * k - 1) * E0 / 2) == 0
assert s.factor(pr(jb) - 4 * k * (6 * k - 1) / E0) == 0
assert s.factor(ue + r * uc) == s.factor(ve + r * vc) == s.factor(un + uc / k) == 0
assert s.factor(ub / uc + (16 * k * k + 16 * k - 3) / E0) == 0
assert (
    s.factor(
        ud / uc
        - (8 * k * k - 8 * k + 1)
        * (512 * k**4 + 256 * k**3 - 416 * k * k + 112 * k - 1)
        / (32 * k * (2 * k - 1) ** 3 * E0)
    )
    == 0
)
assert (
    s.factor(
        uc
        + 8
        * k
        * (6 * k - 1)
        * ((4 * k - 1) ** 2 * (8 * k - 1) * (X - 1) - 1)
        / (E0 * (64 * k * k - 24 * k + 3))
    )
    == 0
)
f = s.factor(vb - ub * vc / uc)
g = s.factor(vd - ud * vc / uc + r * f)
t = 1 - 4 * k
v = 1 - 6 * k
w = 16 * k * k - 4 * k + 1
d = (1 - 2 * k) * (1 - 4 * k - 8 * k * k)
y = X - 1
assert s.factor(g + w / (16 * k * (1 - 2 * k) ** 3 * v)) == 0
assert (
    s.factor(
        f - (t**4 * v * y * y + t * v * w * y + 4 * k * w) / (d * (t * t * v * y + w))
    )
    == 0
)
assert (
    s.factor(
        r.diff(k)
        - 3
        * (4 * k - 1)
        * (256 * k**4 - 176 * k**3 + 64 * k * k - 14 * k + 1)
        / (32 * k * k * (2 * k - 1) ** 3 * (6 * k - 1) ** 2)
    )
    == 0
)
print("global identities PASS")
