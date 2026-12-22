"""Exact verification for DOUBLE-C-TRANSFER. No inverse searches."""

from sympy import QQ, Matrix, Poly, Symbol
from sympy import Rational as Q

X = Symbol("X")
if not __debug__:
    raise RuntimeError("enable assertions")


def p(f):
    return Poly(f, X, domain=QQ)


x, s, Q4, c1 = [p(X**j) for j in (1, 2, 4, 0)]
e = [Q4, s, x, c1]


def poly(col, weights):
    return sum((f.mul_ground(a) for f, a in zip(col, weights, strict=True)), p(0))


def coeffs(P, top):
    return [P.nth(i) for i in range(top)]


def res(A, B):
    return (A * x).quo(B).nth(0)


def data(z):
    d, h = z[:2]
    L = Q4 + s.mul_ground(d) + x.mul_ground(h)
    H = p(X**8) + poly([p(X**i) for i in (6, 5, 4, 3, 2, 1)], z[2:8])
    T = H * L
    out = [H, L, T]
    for idx in [8, 31]:
        v = z[idx : idx + 23]
        mu = T + poly([H, *e[:3]], v[:4])
        diff = H + poly(e[:3], v[5:8])
        P = mu**2 - (diff**2).mul_ground(v[4]) + poly([T, H, *e], v[8:14])
        D = H + poly(e, v[14:18])
        W = poly([T, *e], v[18:])
        Z = P * D + W
        out.append((P, D, W, Z))
    return out


def image(z):
    zs = data(z)
    return Matrix(coeffs(zs[-2][-1], 31) + coeffs(zs[-1][-1], 31))


def jacobian(z):
    cols = []
    for j in range(54):
        # Each monomial has degree at most three in a single input.
        def y(t, j=j):
            v = list(z)
            v[j] += t
            return image(v)

        cols.append((8 * (y(1) - y(-1)) - (y(2) - y(-2))) / 12)
    return Matrix.hstack(*cols)


def rank(A):
    from flint import nmod_mat

    assert all(v.is_Integer for v in A)
    return nmod_mat([[int(v) % 1009 for v in row] for row in A.tolist()], 1009).rank()


z = [(3 * i * i + 7 * i + 2) % 19 - 9 for i in range(54)]
z[8] = 2
z[31] = -3
z[12] = -1
z[35] = 2
H, L, T, C1, C2 = data(z)
h = res(H, L)
assert h
for idx, (P, D, W, Z) in zip([8, 31], [C1, C2], strict=True):
    aa = res(Z, T**2) / (2 * h)
    assert aa == z[idx]
    E = Z.quo(T**2) - H - H.quo(L).mul_ground(2 * aa)
    E = E - p(E.nth(0))
    sigma = res(E * (L**2), H)
    assert sigma
    assert E == D - H - p(D.nth(0))
    lam = -res(Z, (H + E) * H) / sigma
    assert lam == D.nth(0)
print("Two independent octic recoveries verified.")

A = jacobian(z)
for entry, idx in [(0, 8), (31, 31)]:
    M = A[entry : entry + 31, list(range(8)) + list(range(idx, idx + 23))]
    assert rank(M) == 31
    B = A[entry + 13 : entry + 31, idx : idx + 23]
    assert rank(B) == 14
assert rank(A) == 54


def test_low(D):
    return Matrix.hstack(*[Matrix(coeffs(f, 13)) for f in [T, *e, *[D * v for v in e]]])


V = Matrix.hstack(*[Matrix(coeffs(f, 13)) for f in [T, H, *e]])
lo1 = test_low(C1[1])
lo2 = test_low(C2[1])
assert rank(lo1) == rank(lo2) == 9
assert rank(lo1.row_join(lo2)) == 11
assert rank(lo1.row_join(V)) == rank(lo2.row_join(V)) == 9
assert rank(lo1.row_join(lo2)[9:, :]) == 3
# The two nine-dimensional spaces projected mod the common old six
# intersect at a single extra direction.  Its degree is 9 or 10.

# D L differs from T by (D-H)L. Build the actual low columns.
Ua = Matrix.hstack(*[Matrix(coeffs(f, 13)) for f in [H, *e]])
Ya = Ua.row_join(Matrix(coeffs((C1[1] - H) * L, 13)))
Yb = Ua.row_join(Matrix(coeffs((C2[1] - H) * L, 13)))
assert rank(Ya) == rank(Yb) == 6 and rank(Ya.row_join(Yb)) == 7
print(
    "Individual and joint ranks 31 and 54, high rank 14, low spaces 9 and octic intersection 5 verified."
)

P1, D1, W1, Z1 = C1
P2, D2, W2, Z2 = C2
t = (P2 - P1).nth(20)
assert t == 2 * (z[31] - z[8]) != 0
k = t**2 / 4
AA = (P1 + P2).mul_ground(Q(1, 2))
G = (P2 - P1).mul_ground(1 / t)
E0 = (D1 + D2).mul_ground(Q(1, 2)) - H
E1 = (D2 - D1).mul_ground(1 / t)
W0 = (W1 + W2).mul_ground(Q(1, 2))
Ws = (W2 - W1).mul_ground(1 / t)
ct = W0.nth(12)
EC = W0 - T.mul_ground(ct)
D = T + H.mul_ground(E0.nth(4)) + E1.mul_ground(k)
w7 = Ws.mul_ground(k**2) + H.mul_ground(h**4 * k * E0.nth(0))
w8 = (
    EC.mul_ground(k**3)
    + H.mul_ground(h**2 * k**4 * E0.nth(2))
    + AA.mul_ground(h**5 * E0.nth(1))
    + G.mul_ground(k**2 * ct)
)
assert (Z1 + Z2).mul_ground(Q(1, 2)) == AA * (H + E0) + (G * E1).mul_ground(k) + W0
assert (Z2 - Z1).mul_ground(1 / t) == G * (H + E0) + AA * E1 + Ws

# Read every scalar of (6) back.
b4 = (D - T).nth(8)
b1 = w8.nth(24) / h**5
u = w8 - AA.mul_ground(h**5 * b1)
ct1 = u.nth(20) / k**2
u -= G.mul_ground(k**2 * ct1)
b2 = u.nth(8) / (h**2 * k**4)
u -= H.mul_ground(h**2 * k**4 * b2)
w7red = w7 - T.mul_ground(w7.nth(12))
b0 = w7red.nth(8) / (h**4 * k)
assert poly(e, [b4, b2, b1, b0]) == E0
assert (D - T - H.mul_ground(b4)).mul_ground(1 / k) == E1
assert u.mul_ground(1 / k**3) + T.mul_ground(ct1) == W0
assert (w7 - H.mul_ground(b0 * h**4 * k)).mul_ground(1 / k**2) == Ws
print("Exact interpolation and all 18 inverse controls verified.")
