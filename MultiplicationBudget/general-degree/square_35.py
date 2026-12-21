"""Exact pivot and triangular reconstruction checks for history 35."""

from flint import fmpq_mat as Mat
from flint import fmpz_poly as Poly

if not __debug__:
    raise RuntimeError("enable assertions")


X = Poly([0, 1])
L = X**4 + X**2 - X
H = X**8 + X**6 + 2 * X**5 - X**3 + X**2
T = H * L
S = H + 2 * L + 3 * X**2 + X + 2
A = (T + H + L + X) * (T - 2 * H + X**2 - X)
V = [X**0, X, X**2, L, H, T]
B = V + [S * v for v in V]
vv = [v * w for i, v in enumerate(V) for w in V[i:]]
W = vv + [S * v for v in vv]


def pivots(arr):
    matrix = Mat([[q[d] for d in range(44, -1, -1)] for q in arr])
    rows, rk = matrix.rref()
    return [44 - next(j for j, t in enumerate(row) if t) for row in rows.tolist()[:rk]]


def mul(F, arr):
    return [F * b for b in arr]


bp = [20, 16, 12, 10, 9, 8, 6, 4, 2, 1, 0]
wp = [32, 28, 24, *range(22, -1, -1)]
allp = [44, 40, 36, 34, 33, 32, 30, 28, *range(26, -1, -1)]
assert pivots(B) == bp
assert pivots(vv) == [24, 20, 16, 14, 13, 12, 11, 10, 9, 8, 6, 5, 4, 3, 2, 1, 0]
assert pivots(W) == wp
assert pivots(W + mul(A, B)) == allp
assert pivots(B + [A, S * A]) == [32, 24, *bp]
print("B, W, W+AB, old", len(bp), len(wp), len(allp), len(bp) + 2)
print("Projection pivots", allp[:8], "last additional linear row", 23)

# Reconstruct the two actual products and compare to the symmetric identity.
P = 2 * T - H + X**2 - X + 1
Q = T + 3 * H + X**2 + L + 4
D = 2 * T - L + X
E = T + H + L + 2 * X
i, j = 3, -1
e, c = i + j, -i * j


def real_product(k):
    return (A + P + k * Q - (D + k * E)) * (A + P + k * Q + (D + k * E))


J = real_product(j)
I = real_product(i)
assert (I - J).degree() == 36
N = S * ((A + P) ** 2 - D**2) + 2 * ((A + P) * Q - D * E) + (c * S + e) * (Q**2 - E**2)
assert (i - j) * N == (S * (-j) + 1) * I + (S * i - 1) * J
Z = S * (A + P) + Q
delta = N - (Z * Z // S)


def top(q):
    return Poly([int(q[k]) if k >= 27 else 0 for k in range(57)])


u = int(delta[32])
v = int((delta - u * A * S)[28])
assert top(delta - u * A * S - v * A * L) == 0
# Adding (u S + v L)/2 to the six-gate output leaves the chosen 24 and 8 intact.
assert top(4 * N - (2 * Z + u * S + v * L) ** 2 // S) == 0
print("Two distinct real positions and corrected sixth-product square agree.")
