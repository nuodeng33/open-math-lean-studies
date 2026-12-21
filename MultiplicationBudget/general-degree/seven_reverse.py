"""Independent audit of seven_42.py's seed with reverse differentiation.
No import of the original evaluator. Python 3 standard library only.
Usage: python -B seven_reverse.py [path/to/seven_42.py]
"""

import ast
import sys
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
module = ast.parse(
    (
        Path(sys.argv[1])
        if len(sys.argv) > 1
        else Path(__file__).with_name("seven_42.py")
    ).read_text(encoding="utf-8-sig")
)
(seed,) = [
    ast.literal_eval(n.value)
    for n in module.body
    if isinstance(n, ast.Assign)
    and isinstance(n.targets[0], ast.Name)
    and n.targets[0].id == "SEED"
]
assert len(seed) == 45 and all(type(i) == int for i in seed)
active = [i for i in range(45) if i not in (8, 26)]

# Each ball (m,r) describes [m-r,m+r]/S, with integer center and radius.
bits = 224
S = 1 << bits
Z = (0, 0)
O = (S, 0)


def plus(x, y):
    return x[0] + y[0], x[1] + y[1]


def negative(x):
    return -x[0], x[1]


def times(x, y):
    a, b = x
    c, d = y
    u = a * c
    mid = (u + S // 2) // S
    err = abs(u - mid * S) + abs(a) * d + abs(c) * b + b * d
    return mid, (err + S - 1) // S


# Graph over scalar coefficients. A scalar is identified by its node number.
C0 = 45
C1 = 46
nodes = [None] * 47


def op(sign, a, b):
    if sign == "*":
        if a == C0 or b == C0:
            return C0
        if a == C1:
            return b
        if b == C1:
            return a
    if sign in "+-" and b == C0:
        return a
    if sign == "+" and a == C0:
        return b
    nodes.append((sign, a, b))
    return len(nodes) - 1


def combine(A, B, sign="+"):
    from itertools import zip_longest

    return [op(sign, u, v) for u, v in zip_longest(A, B, fillvalue=C0)]


def scale(i, A):
    return [op("*", i, u) for u in A]


def linear(i, basis):
    R = []
    for j, B in enumerate(basis):
        R = combine(R, scale(i + j, B))
    return R


products = []


def product(A, B):
    products.append((len(A) - 1, len(B) - 1))
    R = [C0] * (len(A) + len(B) - 1)
    for i, u in enumerate(A):
        for j, v in enumerate(B):
            R[i + j] = op("+", R[i + j], op("*", u, v))
    return R


def single(a, b):
    return product(combine(a, b, "-"), combine(a, b))


x = [C0, C1]
x2 = product(x, x)
c4 = product(x2, combine(x2, scale(0, x)))
t = op("-", 1, 0)
at = op("*", 0, t)
v = op("+", 2, op("*", 0, at))
raw = product(combine(c4, scale(v, x)), combine(x2, scale(t, x)))
t6 = combine(combine(raw, scale(at, c4), "-"), scale(op("*", t, v), x2), "-")
A = [x, x2, c4]
B = A + [t6]
H = [[C1]] + B
d = single(combine(t6, linear(3, A)), linear(6, A))
for h in H[::-1]:
    d = combine(d, scale(d[len(h) - 1], h), "-")
W = H + [d]
p = single(combine(d, linear(9, B)), linear(13, B))
q = single(combine(d, linear(17, B)), linear(21, B))
# Leave all 25 coefficients of q-p in the graph. Its degree is <= 18
# identically since q,p both have the common d^2 term.
z = combine(q, p, "-")
f = combine(combine(p, scale(25, z)), linear(27, W))
g = combine(scale(26, z), linear(33, W))
out = combine(product(f, g), linear(39, W))
assert len(out) == 49 and len(products) == 7
print(
    "full convolution gate degree envelopes", products, "scalar DAG nodes", len(nodes)
)


def evaluate(radius):
    vals = [
        (u << (bits - 120), radius if i in active else 0) for i, u in enumerate(seed)
    ]
    vals += [Z, O]
    for opn, i, j in nodes[47:]:
        a, b = vals[i], vals[j]
        if opn == "+":
            y = plus(a, b)
        elif opn == "-":
            y = plus(a, negative(b))
        else:
            y = times(a, b)
        vals.append(y)
    for k in z[19:] + out[43:]:
        m, r = vals[k]
        assert abs(m) <= r
    return vals


def gradient(vals, k):
    adj = [Z] * len(vals)
    adj[k] = O
    for l in range(k, 46, -1):
        a = adj[l]
        if a == Z:
            continue
        opn, i, j = nodes[l]
        if opn == "+":
            u, v = a, a
        elif opn == "-":
            u, v = a, negative(a)
        else:
            u, v = times(a, vals[j]), times(a, vals[i])
        adj[i] = plus(adj[i], u)
        adj[j] = plus(adj[j], v)
    return [adj[i] for i in active]


box = evaluate(S >> 60)
center = evaluate(0)
res = [center[k] for k in out[:43]]
res[-1] = plus(res[-1], negative(O))
J = [gradient(box, k) for k in out[:43]]
for k in out[43:]:
    assert all(abs(m) <= r for m, r in gradient(box, k))
assert len(J) == 43 and all(len(row) == 43 for row in J)
print(
    "center target error before preconditioning times 2^110 <=",
    max((abs(a) + b + (S >> 110) - 1) // (S >> 110) for a, b in res),
    flush=True,
)

# An exact integer left inverse up to a common scalar, verified from scratch.
# The candidate M approximates S*J entrywise. The inverse does not use float.
n = 43


def inverse(A):
    rows = [list(row) + [int(i == j) for j in range(n)] for i, row in enumerate(A)]
    prev = 1
    for k in range(n):
        h = next(i for i in range(k, n) if rows[i][k])
        rows[h], rows[k] = rows[k], rows[h]
        pivot = rows[k][k]
        for i, row in enumerate(rows):
            if i == k:
                continue
            a = row[k]
            rows[i] = [(pivot * p - a * q) // prev for p, q in zip(row, rows[k])]
        prev = pivot
    D = abs(prev)
    B = [[u if prev > 0 else -u for u in row[n:]] for row in rows]
    assert D > 0
    for i, row in enumerate(B):
        for j, col in enumerate(zip(*A)):
            assert sum(x * y for x, y in zip(row, col)) == (D if i == j else 0)
    return B, D


M = [[m for m, r in row] for row in J]
B, D = inverse(M)
# R=S*B/D. Then ||I-RJ||_inf <= max_i sum_k |B_ik| sum_j rad(S J_kj)/D.
rowrad = [sum(r for m, r in row) for row in J]
qbound = max(sum(abs(x) * y for x, y in zip(row, rowrad)) for row in B)
ebound = max(
    abs(sum(x * m for x, (m, r) in zip(row, res)))
    + sum(abs(x) * r for x, (m, r) in zip(row, res))
    for row in B
)


def report(name, a):
    e = a.bit_length() - D.bit_length() + 1
    while (a << max(0, -e + 1)) < (D << max(0, e - 1)):
        e -= 1
    print(
        name,
        "< 2^",
        e,
        ", upper bound rounded up on grid 2^-160 =",
        ((a << 160) + D - 1) // D,
    )
    assert (a << max(0, -e)) < (D << max(0, e))


report("||I-RJ||_inf", qbound)
report("||R f(center)||_inf", ebound)
assert qbound << 32 < D and ebound << 121 < D
assert (ebound << 60) + qbound < D
print("PASS: certified self-map and contraction, integer left inverse checked")
