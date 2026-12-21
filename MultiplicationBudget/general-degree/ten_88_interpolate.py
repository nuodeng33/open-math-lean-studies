"""Independent interpolation check of the degree-88 chart.
Python 3 with python-flint. No import of ten_88.py.
"""

from math import comb

from flint import nmod_mat, nmod_poly

if not __debug__:
    raise RuntimeError("enable assertions")

p = 101
X = nmod_poly([0, 1], p)
one = X**0


def evaluate(args):
    it = iter(args)

    def linear(V):
        return sum((next(it) * w for w in V), one - one)

    t, a, c = (next(it) for _ in range(3))
    X2 = X * X
    Q = X2 * (X2 + t * X)
    # Third actual product and its correction by X² and Q.
    w = a - t
    v = c + t * t * w
    R = (Q + v * X) * (X2 + w * X) - t * w * Q - v * w * X2
    W = [X, X2, Q]
    S = (R + linear(W)) * (X2 + linear([X]))
    H = (S + linear(W + [R])) * (R + linear(W))
    W.extend([R])
    B = (H + linear(W + [S])) * (S + linear(W))
    C = (H + linear(W + [S])) * (S + linear(W)) - B
    W.extend([S, H, C])
    D = (B + linear(W)) * (B + linear(W))
    E = (B + linear(W)) * (B + linear(W)) - D
    W.extend([B, E])
    G = (D + linear(W)) * (D + linear(W))
    out = linear([one] + W + [D, G])
    assert next(it, None) is None and out.degree() <= 88
    return out


seed = 7
values = []
for _ in range(90):
    seed = (97 * seed + 23) % 1009
    values.append(seed % 7 - 3)
base = evaluate(values)
assert int(base[88]) == 1
d = 39
rows = []
# Total parameter degree of the output is at most 39 after the
# exact cancellation in the third product.
for i in range(90):
    derivative = one - one
    for j in range(1, d + 1):
        u = values.copy()
        u[i] += j
        scale = ((-1) ** (j + 1) * comb(d, j) * pow(j, -1, p)) % p
        derivative += (evaluate(u) - base) * scale
    rows.append([int(derivative[h]) for h in range(89)])
rank = nmod_mat(rows, p).rank()
assert rank == 89
print("degree 88, direct third product, 39-point differences per parameter")
print(
    "modulus", p, "columns", len(rows), "rank", rank, "leading residue", int(base[88])
)
