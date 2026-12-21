"""Modular verification of the branch-dependent degree-21 scalar."""

import numpy as np
from flint import nmod_mat as mat
from flint import nmod_poly as P

if not __debug__:
    raise RuntimeError("enable assertions")
p = 1009
X = P([0, 1], p)
X2 = X * X
I = X**0


def chart(z):
    z = list(map(int, z))
    t, a, b, c, d, w, q, y, z1, r, u, v = z[:12]
    Q = X**4 + t * X**3
    C = X**6 + a * X**5 + b * X**3
    T = X**7 + c * X**5 + d * X**3
    V = [T, C, Q, X2, X]

    def row(i, V):
        return sum(b * a for b, a in zip(z[i : i + len(V)], V, strict=True))

    H = (T + r * Q + u * X2 + v * X) ** 2 - (w * C + q * Q + y * X2 + z1 * X) ** 2
    W = [H, *V, I]

    def prod(j):
        return (H + row(j, V)) * (H + row(j + 5, V))

    A = prod(12)
    U = prod(22)
    B = U - A
    F = A + z[32] * B + row(33, W)
    G = A + z[40] * B + row(41, W)
    Y = F * G + row(48, W)
    return Y, W, F, G, B


def block(B):
    return mat([[int(f[i]) for i in range(55)] for f in B], p).transpose()


seed = 1
z = []
for i in range(55):
    seed = 48271 * seed % 2147483647
    z.append(seed % p)
z = np.array(z)
Y, W, F, G, B = chart(z)
assert Y.degree() == 56 and Y[55] == 0
assert (F - G).degree() == 21


# The coefficient map has total degree at most 16.
def f(q):
    Y, _, F, G, _ = chart(q)
    return Y, int((F - G)[21]) ** 2 * pow(4, -1, p) % p


M = mat([[pow(i, j, p) for j in range(17)] for i in range(17)], p).inv()
a = [int(M[1, j]) for j in range(17)]
J = []
row = []
for d0 in np.eye(55, dtype=np.int64):
    vals = [f((z + i * d0) % p) for i in range(17)]
    J.append(sum(k * val[0] for k, val in zip(a, vals, strict=True)))
    row.append(sum(k * val[1] for k, val in zip(a, vals, strict=True)) % p)
J = block(J)

assert J.det() == 612
inv = J.inv()
grad = mat([row], p) * inv
T = mat(inv.tolist()[:5], p)
assert grad[0, 3] == 25 and T[0, 3] == 529
minor = grad[0, 3] * T[0, 5] - grad[0, 5] * T[0, 3]
assert minor == 742
assert not grad[0, 4] + int(z[0]) * grad[0, 3]
assert (T * block(W + [F, G])).rank() == 0
assert (grad * block(W + [F, G])).rank() == 0
U = [v * w for i, v in enumerate(W) for w in W[i:]]
assert block(U).rank() == 21
assert (F - G)[20] == 653
print("Chart derivative 612. Gradient entries 25 and 529. Minor 742.")

gradt = np.array(T.tolist(), dtype=np.int64)[0]
v0 = np.zeros(55, dtype=np.int64)
v0[5] = 1
v0[3] = (-int(T[0, 5]) * pow(int(T[0, 3]), -1, p)) % p
vp = np.array(inv.tolist(), dtype=np.int64) @ v0 % p


def coeff2(vv):
    # Second Taylor coefficient of t in the output direction J*vv.
    vals = [chart((z + j * vv) % p)[0] for j in range(17)]
    return int(
        (
            -gradt
            @ np.array(block(vals).tolist(), dtype=np.int64)
            @ np.array(M.tolist(), dtype=np.int64)[2]
        )
        % p
    )


q0 = coeff2(vp)
u = [coeff2(vp + vi) - q0 - coeff2(vi) for vi in np.eye(55, dtype=np.int64)]
h0 = mat([u], p) * inv
b3 = int(T[0, 3])
b5 = int(T[0, 5])
hess = mat([[b3, 0, 0, 0, 0], [0, b5, b3, 0, 0], [0, 0, 0, b5, b3]], p) * T
ht, hc, hh = [mat([l], p) for l in hess.tolist()]
h0c = int((h0 * block([W[2]]))[0, 0])
h0t = int((h0 * block([W[1]]))[0, 0])
assert (q0, h0c, h0t) == (904, 202, 268)
# Test the second isotropic plane with vectors C' = C - h0c/q0 * v0
Ccoef = (-h0c * pow(int(q0), -1, p)) % p
Tcoef = (-h0t * pow(int(q0), -1, p)) % p
G0 = P(v0.tolist(), p)
C1 = W[2] + Ccoef * G0
T1 = W[1] + Tcoef * G0
HC = hc - Ccoef * h0
HT = hh - Tcoef * h0
HH = X**14
for jj in range(1, 15):
    HH += X ** (14 - jj) * (int((Y - HH**4)[56 - jj]) * pow(4, -1, p) % p)
W1 = [HH, T1, C1, *W[3:]]
r0 = mat(ht.tolist() + HC.tolist() + HT.tolist(), p)
U1 = [v * w for i, v in enumerate(W1) for w in W1[i:]]
V1 = [row for v in W1 for row in (r0 * block([A * v for A in U1])).tolist()]
assert mat(V1, p).rank() == 20
print("Tangent quadric 904,202,268. Rejected plane rank 20.")
for k0, gr0 in enumerate(grad.tolist() + T.tolist()):
    g0 = [int(co) for co in gr0]
    g3, g5 = g0[3], g0[5]
    B = mat([[g3, 0, 0, 0, 0], [0, g5, g3, 0, 0], [0, 0, 0, g5, g3]], p) * T
    V0 = [row for v in W for row in (B * block([A * v for A in U])).tolist()]
    assert mat(V0, p).rank() == 18 and g3
    if k0 != 1:
        assert (g3 * b5 - g5 * b3) % p
print("For K, t, a, b, c, d, rank 18 and nonzero cubic derivative.")


def shifts(y):
    # A translation in one terminal input fixes the quartic data and K.
    J = []
    row = []
    for d0 in np.eye(55, dtype=np.int64):
        vals = [f((y + i * d0) % p) for i in range(17)]
        J.append(sum(k * val[0] for k, val in zip(a, vals, strict=True)))
        row.append(sum(k * val[1] for k, val in zip(a, vals, strict=True)) % p)
    J = block(J)
    inv = J.inv()
    grd = mat([row], p) * inv
    return [grd[0, 3]] + [inv[i, 3] for i in range(5)]


Shift = mat(
    [shifts(z)] + [shifts(z + np.eye(55, dtype=np.int64)[j]) for j in range(33, 38)], p
)
assert Shift.det() == 794
print("Six shifts on the fixed data: determinant", Shift.det())


def marks(z, W, F, G):
    t, a, b, c, d = (P([int(e)], p) for e in z[:5])
    H = W[0]
    x = P([0, 1], p)  # position variable
    i2 = pow(2, -1, p)
    v0 = (F - H * H) // H
    v1 = (G - F) // H

    def drop(w):
        return w - int(w[0])

    v0, v1 = drop(v0), drop(v1)
    v = [
        v0 * v0 - 4 * (F - H * H - H * v0),
        2 * v0 * v1 - 4 * (G - F - H * v1),
        v1 * v1,
    ]
    assert all(R.degree() <= 14 for R in v)
    v = [R - int(R[14]) * H for R in v]
    r = [P([int(R[j]) for R in v], p) for j in range(15)]
    A = r[13] * i2
    b12 = r[12] - 2 * a * A
    k = int(H[12]) - 2 * c
    assert k
    ik = pow(int(k[0]), -1, p)
    j = (r[11] - 2 * c * A - 2 * a * b12) * i2
    m = (int(H[11]) - 2 * a * k) * i2
    nu = 2 * d + 2 * t * m + c * c + a * a * k - int(H[10])
    L = 2 * j + nu * A * ik
    N = r[10] + (nu * ik - a * a) * b12 - 2 * (b + c * a + m) * A - 2 * t * j
    gcd1 = A * N * N - b12 * N * L - k * A * L * L
    assert gcd1.degree() == 5 and gcd1.gcd(gcd1.derivative()).degree() == 0
    cut = b12 * b12 + 4 * k * A * A
    assert cut.degree() == 4 and cut.gcd(cut.derivative()).degree() == 0
    assert gcd1.gcd(cut).degree() == 0
    def_guard = N * N + k * L * L
    assert gcd1.gcd(def_guard).degree() == 0

    def inverse(w):
        gd, uu, _ = w.xgcd(gcd1)
        assert gd.degree() == 0
        return uu % gcd1

    inverse(A)
    alpha = N * inverse(L) % gcd1
    h = (A * alpha - b12) * ik % gcd1
    ih = inverse(h)
    w4 = (j + m * h) % gcd1
    u = c * h + a * A
    v = d * h + b * A + t * w4
    w2 = ((r[9] + int(H[9]) * h) * i2 - (c + a * alpha) * w4 - alpha * v) % gcd1
    w1 = ((r[8] + int(H[8]) * h) * i2 - alpha * w2 - (u * v + w4 * w4 * i2) * ih) % gcd1
    D = [0, w1, w2, v, w4, u, A, h]
    rem = []
    for i in range(3, 14):
        rr = sum(D[q] * D[i - q] for q in range(8) if 0 <= i - q <= 7)
        rem.append((rr * ih - r[i] - int(H[i]) * h) % gcd1)
    assert not any(rem[5:])
    v5 = rem[2] - c * rem[4] - a * rem[3]
    v3 = rem[0] - d * rem[4] - b * rem[3] - t * rem[1]
    gg = gcd1.gcd(v3).gcd(v5)
    assert gg == P([756, 106, 1], p) and (h % gg) == P([428, 136], p)
    line = int(z[32]) + int(z[40] - z[32]) * x
    assert not (line * (line - 1)) % gg
    for pos in (0, 1):
        where = (pos - int(z[32])) * pow(int(z[40] - z[32]), -1, p) % p
        assert h(where) == int(z[12 + pos * 10] - z[17 + pos * 10]) ** 2 % p
    print("Quintic", gcd1)
    print("Pair divisor", gg, "square test", h % gg)
    # Fifth gate: elimination in the scale h=1 of FIFTH-55.md.
    t, a, b, c, d, w, l, y, z1, r, u, v = map(int, z[:12])
    aa2 = 2 * (w * (c + a * a) - l)
    aa1 = 2 * (w * r + a * l - w * b - l * t)
    bb2 = 2 * (t * (w * b + l * t) + d * w + a * b * w)
    bb1 = 2 * w * (u - t * (d + r * t) + a * d - b * c) + 2 * b * l
    assert aa2 % p and (t * aa2 + 2 * aa1) % p
    assert (aa1 * (bb2 - 2 * y) - aa2 * (bb1 + 2 * t * y - 2 * z1)) % p
    assert w % p and (w * w - 2 * c + int(H[12])) % p == 0
    print("Fifth quadratic has full degree and simple root.")


marks(z, W, F, G)
