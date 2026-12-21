"""Independent interval minor for the 18-product preparation.
Usage: python -B complementary_35_minor.py [path/to/seven_42.py].
Uses only the integer seed in that file and the Python standard library.
"""

import ast
import sys
from itertools import permutations
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
source = (
    Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("seven_42.py")
)
(seed,) = [
    ast.literal_eval(n.value)
    for n in ast.parse(source.read_text(encoding="utf-8-sig")).body
    if isinstance(n, ast.Assign)
    and isinstance(n.targets[0], ast.Name)
    and n.targets[0].id == "SEED"
]
s = 1 << 200
q = s >> 60
params = [
    (v << 80, v << 80) if i in (8, 26) else ((v << 80) - q, (v << 80) + q)
    for i, v in enumerate(seed)
]
zero = (0, 0)
one = (s, s)


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def neg(x):
    return -x[1], -x[0]


def mul(x, y):
    u = [i * j for i in x for j in y]
    return min(u) // s, -((-max(u)) // s)


def mono(i):
    return [zero] * i + [one]


def shift(f, c, g):
    out = f + [zero] * max(0, len(g) - len(f))
    for i, b in enumerate(g):
        out[i] = add(out[i], mul(c, b))
    return out


def prod(f, g):
    out = [zero] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            out[i + j] = add(out[i + j], mul(a, b))
    return out


def lin(f, j, basis):
    for i, g in enumerate(basis):
        f = shift(f, params[j + i], g)
    return f


def square_diff(f, g):
    return shift(prod(f, f), neg(one), prod(g, g))


def entry(f, i):
    return f[i] if i < len(f) else zero


def determinant(cols, rows):
    assert len(cols) == len(rows)
    out = zero
    for ids in permutations(range(len(rows))):
        u = one
        for i, j in enumerate(ids):
            u = mul(u, entry(cols[i], rows[j]))
            if sum(t > j for t in ids[:i]) % 2:
                u = neg(u)
        out = add(out, u)
    return out


C = lin(mono(4), 0, [mono(3)])
T = lin(mono(6), 1, [mono(5), mono(3)])
A = [mono(1), mono(2), C]
H = A + [T]
D = square_diff(lin(T, 3, A), lin([], 6, A))
for f in reversed([mono(0)] + H):
    D = shift(D, neg(D[len(f) - 1]), f)
P, Q = [square_diff(lin(D, i, H), lin([], i + 4, H)) for i in (9, 17)]
# XT = X^7 exactly at the certified point.
piv35 = {0, 1, 2, 6, 3, 7, 12, 15, 21, 23, 24, 25, 26, 27}
rows35 = sorted(set(range(35)) - piv35 - {i + 7 for i in piv35} - {4, 11})
assert rows35 == [5, 16, 17, 18, 20, 29]
cols35 = [D, P, Q] + [[zero] * 7 + f for f in (D, P, Q)]
u, v = determinant(cols35, rows35)
print("35-block determinant times 10^15 in", u * 10**15 // s, -((-v * 10**15) // s))
assert -486825722889 * s < u * 10**15 <= v * 10**15 < -486825722888 * s
