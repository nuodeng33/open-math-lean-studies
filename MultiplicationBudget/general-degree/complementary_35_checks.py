"""Independent checks for COMPLEMENTARY.md. Python 3.9+, standard library.

Usage: python -B complementary_35_checks.py [path/to/seven_42.py]
Only the 45 integers of SEED are read. No original evaluator is imported.
A modular check at the rational center does not assert that center is the
real solution of the 43 original coefficient equations.
"""

import ast
import sys
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

src = (
    Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("seven_42.py")
)
(seed,) = [
    ast.literal_eval(n.value)
    for n in ast.parse(src.read_text(encoding="utf-8-sig")).body
    if isinstance(n, ast.Assign)
    and isinstance(n.targets[0], ast.Name)
    and n.targets[0].id == "SEED"
]
prime = 998244353
assert len(seed) == 45


# Sparse polynomial differential in fixed controls, values have key -1.
def addpoly(a, b):
    c = dict(a)
    for j, y in b.items():
        c[j] = (c.get(j, 0) + y) % prime
    return {j: y for j, y in c.items() if y}


def mulpoly(a, b):
    c = {}
    for i, x in a.items():
        for j, y in b.items():
            c[i + j] = (c.get(i + j, 0) + x * y) % prime
    return {j: y for j, y in c.items() if y}


def mon(n, c=1):
    return {-1: {n: c % prime}} if c % prime else {}


def value(i):
    return i.get(-1, {})


def add(*terms):
    c = {}
    for a in terms:
        for j, t in a.items():
            c[j] = addpoly(c.get(j, {}), t)
    return c


def mult(a, b):
    return add(
        {j: mulpoly(t, value(b)) for j, t in a.items()},
        {j: mulpoly(t, value(a)) for j, t in b.items() if j != -1},
    )


def neg(a):
    return mult(mon(0, -1), a)


def coeff(a, n):
    return {j: {0: t[n]} for j, t in a.items() if n in t}


def new(basis):
    global cursor
    ans = {}
    for u in basis:
        ans[cursor] = value(u)
        cursor += 1
    return ans


def rank(Y, d):
    R = {}
    for j, c in Y.items():
        assert all(i <= d for i in c)
        if j == -1:
            continue
        v = dict(c)
        while v:
            t = max(v)
            if t not in R:
                inv = pow(v[t], -1, prime)
                R[t] = {u: w * inv % prime for u, w in v.items()}
                break
            w = v[t]
            v = addpoly(v, {u: -w * y for u, y in R[t].items()})
    return len(R)


def original():
    def param(i):
        c = mon(0, seed[i] * pow(2, -120, prime))
        if i not in (8, 26):
            c[i] = {0: 1}
        return c

    def combo(i, A):
        return add(*(mult(param(i + j), f) for j, f in enumerate(A)))

    def pair(u, v):
        return mult(add(u, v), add(u, neg(v)))

    # The first three products have the following exact normal forms.
    C = add(mon(4), mult(param(0), mon(3)))
    T = add(mon(6), mult(param(1), mon(5)), mult(param(2), mon(3)))
    A = [mon(1), mon(2), C]
    B = A + [T]
    H = [mon(0)] + B
    D = pair(add(T, combo(3, A)), combo(6, A))
    for h in reversed(H):
        D = add(D, neg(mult(coeff(D, max(value(h))), h)))
    W = H + [D]
    P, Q = [pair(add(D, combo(i, B)), combo(i + 4, B)) for i in (9, 17)]
    Z = add(Q, neg(P))
    F = add(P, mult(param(25), Z), combo(27, W))
    G = add(mult(param(26), Z), combo(33, W))
    Y = add(mult(F, G), combo(39, W))
    assert value(T) == {6: 1} and rank(Y, 42) == 43
    return Y, W + [P, Q], T


def higher(k):
    h = 35
    global cursor
    cursor = 45
    Y, R, T = original()
    reg = {1: mon(1), 2: mon(2), 6: T}
    ops = [(1, 2), (6, 1), (6, 6), (12, 3), (15, 6), (21, 2)]
    ops += [(i, 1) for i in range(23, 27)] + [(12, 23)]
    low = shifted = [i + j for i, j in ops[:-1]]
    B = mult(T, mon(1))
    assert len(ops) == 11
    for i, j in ops:
        reg[i + j] = mult(reg[i], reg[j])
        assert value(reg[i + j]) == {i + j: 1}
    W = R + [reg[i] for i in low]
    U = R + [reg[i] for i in shifted]
    assert rank(add(new(W), mult(B, new(U))), h - 1) == h
    A = reg[h]
    cur = Y
    for _ in range(k):
        cur = add(mult(add(A, new(U)), add(cur, B)), neg(Y), new(W))
    d = 42 + h * k
    got = rank(cur, d)
    assert got == d + 1
    print(
        "higher seed at dyadic center", h, k, "products", 7 + len(ops) + k, "rank", got
    )


def difference(a, k):
    global cursor
    cursor = 0
    B = add(mon(a), new([mon(i) for i in range(a + 1)]))
    A = mon(2 * a)
    old = {}
    W = [mon(j) for j in range(a)]
    for _ in range(k):
        prev = old
        old = add(mult(add(A, new(W)), add(old, B)), new(W))
    ans = add(old, neg(prev))
    d = a * (2 * k + 1)
    assert value(ans) == {d: 1} and rank(ans, d) == d + 1
    print("difference", a, k, "products", a + k, "rank", d + 1)


if __name__ == "__main__":
    for a, k in [(1, 1), (3, 2), (4, 4), (9, 8), (12, 12)]:
        difference(a, k)
    for k in [1, 2, 4]:
        higher(k)
