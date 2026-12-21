"""Independent interpolation check of the degree-71 chart.
Python 3 with python-flint. No import of odd_frontier.py.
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

    t, a, b, c = (next(it) for _ in range(4))
    X2 = X * X
    Q = X2 * (X2 + t * X)
    # The true third product, using u-w=1.
    u = (a - t * t + 1) * pow(2, -1, p) % p
    w = (u - 1) % p
    s = (b - t * (u + w)) % p
    z = (c + t * (u * w + t * s) - w * s) % p
    v = (s - z) % p
    R = (Q + u * X2 + v * X) * (Q + w * X2 + z * X) - (u * w + t * s) * Q - v * z * X2
    H = (R + linear([X, X2, Q])) * X
    W = [X, X2, Q, R]
    B = (H + linear(W)) * (H + linear(W))
    C = (H + linear(W)) * (H + linear(W)) - B
    W.extend((H, C))
    D = (B + linear(W)) * (B + linear(W))
    E = (B + linear(W)) * (B + linear(W)) - D
    W.append(B)
    G = (D + linear(W + [E])) * (E + linear(W))
    out = linear([one] + W + [D, E, G])
    assert next(it, None) is None and out.degree() <= 71
    return out


seed = 7
values = []
for _ in range(73):
    seed = (97 * seed + 23) % 1009
    values.append(seed % 7 - 3)
base = evaluate(values)
assert int(base[71]) == 59
d = 22
rows = []
# Each output coordinate has total weight degree at most 22 after
# reduction of the third product. Interpolate the derivative at zero.
for i in range(73):
    derivative = one - one
    for j in range(1, d + 1):
        u = values.copy()
        u[i] += j
        scale = ((-1) ** (j + 1) * comb(d, j) * pow(j, -1, p)) % p
        derivative += (evaluate(u) - base) * scale
    rows.append([int(derivative[h]) for h in range(72)])
rank = nmod_mat(rows, p).rank()
assert rank == 72
print("degree 71, direct third product, 22-point differences per parameter")
print(
    "modulus", p, "columns", len(rows), "rank", rank, "leading residue", int(base[71])
)
