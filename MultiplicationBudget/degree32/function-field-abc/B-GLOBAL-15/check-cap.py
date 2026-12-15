"""Absolute B transfer degrees. Exact conic projection and oriented cap check.
Run with Python 3 and python-flint 0.9.0. No upstream import or network.
"""

import itertools

from flint import arb, arb_mat, arb_poly, fmpz, nmod_poly
from flint import ctx as flint_ctx
from flint import fmpq as Q
from flint import fmpq_mpoly_ctx as ctx
from flint import fmpz_poly as Pz

if not __debug__:
    raise RuntimeError("The certificate needs assertions enabled")


# Monomial model A=1, B>0.  Use reciprocal polynomials, and substitute y=B*y'.
DH = ctx.get(("z", "w", "x", "y", "s", "d"))
B, w1, x1, y1, s1, d1 = DH.gens()


def mul(a, b, n=27):
    return [
        sum(a[i] * b[j - i] for i in range(max(0, j + 1 - len(b)), min(j + 1, len(a))))
        for j in range(n + 1)
    ]


def inv(a, n=27):
    assert a[0] == 1
    b = [Q(1)]
    for j in range(1, n + 1):
        b.append(-sum(a[i] * b[j - i] for i in range(1, min(j + 1, len(a)))))
    return b


L = [Q(1), 0, Q(-3, 2), -3 * B / 2]
H = [Q(1), 0, 1, B, 0, 5 * B / 2, 0, 0]
for i in (4, 6, 7):
    H[i] = -mul(mul(H, H), mul(H, mul(L, L)), i)[i] / 3
p = inv(mul(mul(H, H), mul(L, L)))[9] / 3
n = inv(mul(mul(H, H), L))[13]
h = 10 * B
q = w1**2 - w1 * p / h + (p / h) ** 2 + n / h
J = L + [3 * w1]
T0 = mul(H, L + [w1], 12)
T0[9] += p
for i, c in enumerate(J):
    T0[8 + i] += s1 * c
T0[10] += x1
T0[11] += B * y1
T0[12] += d1
gx = inv(T0)
bx = mul(J, gx)


def ev(x):
    # Rename first generator z after replacing B**2.
    assert all(e[0] % 2 == 0 for e in x.monoms())
    return DH.from_dict({(e[0] // 2,) + e[1:]: c for e, c in x.to_dict().items()})


def divB(x):
    assert not x % B
    return ev(x // B)


rows = [
    ev(q),
    divB(gx[21]),
    ev(gx[22]),
    divB(gx[23]),
    divB(bx[25]),
    ev(bx[26]) + divB(bx[27]),
    divB(bx[27]),
]
print("Model, term counts:", [len(x.monoms()) for x in rows])
D = ctx.get(("w", "z", "s"))
w, Z, s = D.gens()
q0 = w * w - (11 + 2 * Z) * w / 12 + (11 + 2 * Z) ** 2 / 144 - 11 * (7 + 10 * Z) / 160


def pieces(t, de):
    # Homogenize in d,x,y with the fourth variable c.
    out = {}
    for (iz, iw, ix, iy, iss, id_), v in t.to_dict().items():
        ii = (0,) * id_ + (1,) * ix + (2,) * iy
        assert len(ii) <= de
        ii += (3,) * (de - len(ii))
        out.setdefault(ii, {})[iw, iz, iss] = v
    return {ij: D.from_dict(x) for ij, x in out.items()}


assert pieces(rows[0], 0) == {(): q0}
G = [pieces(t, 2) for t in rows[1:4]]
J0, J6 = [[r[i,] for i in range(4)] for r in (pieces(x, 1) for x in rows[4:6])]


def quad0(u):
    return [sum(t * u[i] * u[j] for (i, j), t in r.items()) for r in G]


def det(A):
    a, b, c = A
    return sum(
        a[i] * (b[(i + 1) % 3] * c[(i + 2) % 3] - b[(i + 2) % 3] * c[(i + 1) % 3])
        for i in range(3)
    )


# Restrict the three quadrics to the projective kernel line.  Cancel only
# universal factors, before reducing to the conic.
def el(a, b, ij=(0, 1)):
    i, j = ij
    d = a[i] * b[j] - a[j] * b[i]

    def ker(k):
        u = [D.constant(0)] * 4
        u[k] = d
        u[i] = a[j] * b[k] - a[k] * b[j]
        u[j] = a[k] * b[i] - a[i] * b[k]
        return u

    u, v = [ker(k) for k in range(4) if k not in ij]
    h0, h2, hh = quad0(u), quad0(v), quad0([x + y for x, y in zip(u, v)])
    h1 = [x - y - z for x, y, z in zip(hh, h0, h2)]
    t = det([h0, h1, h2])
    assert not t % d**3
    t = t // d**3

    def cross(i, j):
        return [l[i] * m[j] - l[j] * m[i] for l, m in [(h1, h2), (h2, h0), (h0, h1)]]

    V = [cross(i, j) for i, j in [(1, 2), (2, 0), (0, 1)]]

    def bil(v, w):
        return v[0] * w[2] + v[2] * w[0] - 2 * v[1] * w[1]

    U = [bil(V[i], V[i]) for i in (0, 2)]
    assert all(not x % d**4 for x in U)
    U = [x // d**4 for x in U]
    return [v % q0 for v in [t] + U]


T, V0, V2 = el(J0, J6)

# Guard for compactness of the first five equations on the closed conic disk.
# At S=G=0, M11+M21/B and R/B are read from the two affine rows.
a1 = {ii: p % q0 for ii, p in pieces(rows[5], 1).items()}


def endpoint(t):
    val = t.compose((11 + 2 * Z) / 24, Z, s)
    return val % (20 * Z**2 - 440 * Z + 143)


assert endpoint(-a1[0,]) == (-6325 * Z / 96 + Q(715, 32)) + (1331 * Z / 48 - Q(429, 40))
assert endpoint(-J0[3].derivative("s")) == 803 * Z / 48 - Q(429, 80)
for low, high in [(Q(329, 1000), Q(330, 1000)), (Q(21670, 1000), Q(21671, 1000))]:

    def K(z):
        return 20 * z * z - 440 * z + 143

    assert K(low) * K(high) < 0
    for z in [low, high]:
        assert (-6325 * z / 96 + Q(715, 32)) + (1331 * z / 48 - Q(429, 40)) < 0
        assert 803 * z / 48 - Q(429, 80) > 0
# Work in Z[z,v]/(v^2+15 K), v=120w-55-10z.
ZZ = Pz([0, 1])
disc = -15 * (20 * ZZ**2 - 440 * ZZ + 143)


class Ring:
    __slots__ = ("x", "y")

    def __init__(self, x=0, y=0):
        self.x = x if isinstance(x, Pz) else Pz([x])
        self.y = y if isinstance(y, Pz) else Pz([y])

    def __bool__(self):
        return bool(self.x or self.y)

    def __neg__(self):
        return Ring(-self.x, -self.y)

    def __add__(self, b):
        return Ring(self.x + b.x, self.y + b.y)

    def __sub__(self, b):
        return Ring(self.x - b.x, self.y - b.y)

    def __mul__(self, b):
        return Ring(self.x * b.x + disc * self.y * b.y, self.x * b.y + self.y * b.x)

    def __pow__(self, n):
        assert n >= 0
        if not n:
            return Ring(1)
        if n == 1:
            return self
        return self * self ** (n - 1)

    def norm(self):
        return self.x**2 - disc * self.y**2

    def __floordiv__(self, b):
        n = b.norm()
        p = self * Ring(b.x, -b.y)
        x, r = divmod(p.x, n)
        y, t = divmod(p.y, n)
        assert not r and not t
        return Ring(x, y)


def frompoly(x):
    n = x.degrees()[2] + 1
    c = fmpz(1)
    for a in x.coeffs():
        c = c.lcm(a.q)
    out = [Ring() for _ in range(n)]
    for (i, j, k), a in x.to_dict().items():
        q = a.p * (c // a.q)
        assert i in (0, 1)
        if not i:
            out[k].x[j] += 120 * q
        else:
            out[k].x[j] += 55 * q
            out[k].x[j + 1] += 10 * q
            out[k].y[j] += q
    g = fmpz(0)
    for a in out:
        g = g.gcd(a.x.content()).gcd(a.y.content())
    return [Ring(x.x // g, x.y // g) for x in out]


def prem(f, g):
    k = len(f) - len(g) + 1
    while len(f) >= len(g):
        c = f[-1]
        m = len(f) - len(g)
        f = [
            a * g[-1] if i < m else a * g[-1] - c * g[i - m]
            for i, a in enumerate(f[:-1])
        ]
        k -= 1
        while f and not f[-1]:
            f.pop()
    if k > 0:
        f = [x * (g[-1] ** k) for x in f]
    return f


def subres(f, g):
    if len(f) < len(g):
        f, g = g, f
    d = len(f) - len(g)
    h = prem(f, g)
    if not d % 2:
        h = [-a for a in h]
    c = -(g[-1] ** d)
    while h:
        yield h
        f, g = g, h
        d = len(f) - len(g)
        b = -f[-1] * (c**d)
        h = [x // b for x in prem(f, g)]
        c = ((-g[-1]) ** d) // (c ** (d - 1)) if d > 1 else -g[-1]


assert q0 * 14400 == (120 * w - 55 - 10 * Z) ** 2 + 15 * (20 * Z**2 - 440 * Z + 143)
K = 20 * ZZ**2 - 440 * ZZ + 143
P0, P1, P2 = map(frompoly, (T, V0, V2))
# At K=0, v=0: exact degrees in s, then gcd mod 103 over one of
# the two residue fields. K is irreducible over Q.
for pol, de in [(P0, 7), (P1, 10)]:
    assert all(not a.x % K for a in pol[de + 1 :])
    assert pol[de].x % K


def at_end(t):
    return nmod_poly([int(c.x(15) % 103) for c in t], 103)


assert K(15) % 103 == 0
f1, f2 = at_end(P0), at_end(P1)
assert (f1.degree(), f2.degree(), f1.gcd(f2).degree()) == (7, 10, 0)

chain = list(subres(P0, P1))
chain2 = list(subres(P0, P2))
assert [len(x) for x in chain] == [9, 8, 7, 6, 5, 4, 3, 2, 1]
assert [len(x) for x in chain2] == [9, 8, 7, 6, 5, 4, 3, 2, 1]
# In this regular sequence the final subresultant is a constant
# times the resultant, with the constant independent of z,v.
r = chain[-1][0].norm().gcd(chain2[-1][0].norm())
assert not r % (K**8)
p224 = r // (K**8)
assert p224.degree() == 224 and p224.gcd(p224.derivative()).degree() == 0
print("Conic norm gcd = K^8 times a squarefree polynomial of degree", p224.degree())


def posroots(p):
    from flint import fmpq

    def walk(a, b, d):
        n = p.degree()
        # Form p((a+(b-a)x)/d), reverse then shift by 1.
        pp = Pz([p[i] * d ** (n - i) for i in range(n + 1)])(Pz([a, b - a]))
        assert pp[0] and pp.degree() == n
        seq = Pz(list(reversed(pp.coeffs())))(Pz([1, 1])).coeffs()
        assert seq[0] and seq[-1]
        signs = [1 if x > 0 else -1 for x in seq if x]
        v = sum(i != j for i, j in itertools.pairwise(signs))
        if v == 1:
            yield fmpq(a, d), fmpq(b, d)
        if v > 1:
            yield from walk(a * 2, a + b, d * 2)
            yield from walk(a + b, b * 2, d * 2)

    yield from walk(0, 22, 1)


rr = list(posroots(p224))
assert len(rr) == 16
print("Descartes isolates", len(rr), "simple roots for 0<z<22")
flint_ctx.prec = 4608


def sign(x):
    assert x > 0 or x < 0, x
    return 1 if x > 0 else -1


def refine(p, a, b):
    orig_a, orig_b = a, b
    f = arb_poly(p)
    df = f.derivative()
    a, b = arb(a), arb(b)
    s = sign(f(a))
    assert sign(f(b)) == -s
    for _ in range(48):
        z = (a + b) / 2
        if sign(f(z)) == s:
            a = z
        else:
            b = z
    for _ in range(9):
        z = (z - f(z) / df(z)).mid()
    eps = arb(2) ** (-3800)
    assert sign(f(z - eps)) == s and sign(f(z + eps)) == -s
    assert a < z - eps and z + eps < b
    assert z - arb(2) ** (-295) > arb(orig_a) and z + arb(2) ** (-295) < arb(orig_b)
    return arb(z, eps)


def evalm(f, u):
    def evmon(e):
        v = arb(1)
        for x, n in zip(u, e):
            if n:
                v *= x**n
        return v

    return sum(arb(c) * evmon(e) for e, c in f.terms())


jac = [[f.derivative(i) for i in range(6)] for f in rows[:6]]


def jacobian(u):
    return arb_mat([[evalm(t, u) for t in row] for row in jac])


def unique_check(u):
    # A separate contraction mapping certificate establishes existence.
    rad = arb(2) ** (-300)
    center = [x.mid() for x in u]
    box = [arb(c, rad) for c in center]
    assert all(x.contains_interior(y) for x, y in zip(box, u))
    assert box[0] > 0 and box[0] < 22
    inv = jacobian(center).inv()
    deriv = arb_mat(
        [[int(i == j) for j in range(6)] for i in range(6)]
    ) - inv * jacobian(box)
    disp = inv * arb_mat([[evalm(t, center)] for t in rows[:6]])
    for i in range(6):
        assert abs(disp[i, 0]) + sum(abs(deriv[i, j]) * rad for j in range(6)) < rad
    return sign(jacobian(box).det()), sign(evalm(rows[-1], box))


def flow(z):
    def evalz(a):
        return arb_poly(a)(z)

    eq = chain[-1][0]
    assert sign(evalz(eq.y))
    v = -evalz(eq.x) / evalz(eq.y)
    assert (v**2 - evalz(disc)).contains(0)
    w = (55 + 10 * z + v) / 120

    def evalv(a):
        return evalz(a.x) + v * evalz(a.y)

    assert all(sign(evalv(a[-1])) for a in [P1, P0] + chain[:-1])
    s = -evalv(chain[-2][0]) / evalv(chain[-2][1])
    assert s.is_finite()
    L0, L6 = [[evalm(t, [w, z, s]) for t in row] for row in [J0, J6]]
    det = L0[0] * L6[1] - L6[0] * L0[1]
    assert sign(det)

    def match(i):
        return [
            (L0[1] * L6[i] - L6[1] * L0[i]) / det,
            (L6[0] * L0[i] - L0[0] * L6[i]) / det,
        ]

    d0, x0 = match(3)
    dy, xy = match(2)

    def test(y):
        u = [z, w, x0 + xy * y, y, s, d0 + dy * y]
        return [evalm(t, u) for t in rows[1:4]]

    r0, rp, rm = map(test, [0, 1, -1])
    r1 = [(a - b) / 2 for a, b in zip(rp, rm)]
    r2 = [(a + b) / 2 - c for a, b, c in zip(rp, rm, r0)]
    assert sign(r1[0] * r2[1] - r1[1] * r2[0])
    y = (r0[1] * r2[0] - r0[0] * r2[1]) / (r1[0] * r2[1] - r1[1] * r2[0])
    u = [z, w, x0 + xy * y, y, s, d0 + dy * y]
    sgn, last = unique_check(u)
    print(f"z ~ {float(z.mid()):.10f}   det {sgn:+d}   b2 {last:+d}")
    return sgn, last


assert all((b - a) > Q(1, 2**200) for a, b in rr)
sgns = [flow(refine(p224, a, b)) for a, b in rr]
positive = sum(i for i, j in sgns if j > 0)
negative = sum(i for i, j in sgns if j < 0)
assert (positive, negative) == (2, -2)
assert sum(j > 0 for i, j in sgns) == 6
print("Oriented boundary sums", positive, negative, "; cap degree", -positive)
