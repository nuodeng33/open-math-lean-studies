"""Independent coefficient-forward proof for 12 products. Python 3.9+."""

P = 257

# A line is specified by its leading register and ordered free indices.
x = (0, ())
q = (1, (0,))
r = (2, (0, 1))
h = (3, (0, 1, 2))
b = (4, (0, 1, 2, 3))
c = (5, (0, 1, 2, 3, 4))
d = (6, (0, 1, 2, 3, 4, 5, 7, 8))
f = (9, (0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11))

gates = [
    (x, x, None),
    (q, q, None),
    (r, r, None),
    (h, r, None),
    (b, r, None),
    (c, c, None),
    (c, c, 6),
    (c, c, 6),
    (d, d, None),
    (d, d, 9),
    (d, d, 9),
    (f, f, None),
]
n = 1 + sum(len(a[1]) + len(b[1]) for a, b, _ in gates) + len(gates) + 1
seed = 1
draws = []
for _ in range(n - 1):
    seed = seed * 48271 % 2147483647
    draws.append(seed % P)


def plus(a, b, t=1):
    c = list(a) + [0] * max(0, len(b) - len(a))
    for i, x in enumerate(b):
        c[i] = (c[i] + t * x) % P
    while c and c[-1] == 0:
        c.pop()
    return c


def mul(a, b):
    if not a or not b:
        return []
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                c[i + j] += x * y
    return [x % P for x in c]


def propagate():
    # component zero is the value, component j+1 is derivative j
    V = [[[0, 1]] + [[] for _ in range(n)]]
    count = 0

    def line(form):
        nonlocal count
        i, indices = form
        C = V[i][:] if i is not None else [[] for _ in range(n + 1)]
        for j in indices:
            C = [plus(a, b, draws[count]) for a, b in zip(C, V[j])]
            C[count + 1] = plus(C[count + 1], V[j][0])
            count += 1
        return C

    for l, r, s in gates:
        A = line(l)
        B = line(r)
        C = [mul(A[0], B[0])]
        for j in range(1, n + 1):
            C.append(plus(mul(A[j], B[0]), mul(A[0], B[j])))
        if s is not None:
            C = [plus(a, b, -1) for a, b in zip(C, V[s])]
        V.append(C)
    out = line((None, range(len(V))))
    if count != n - 1:
        raise ArithmeticError
    out[-1] = [1]
    return [T[0] for T in V], out


def basis(cols):
    B = {}
    pivots = []
    for indices, C in enumerate(cols):
        while C and len(C) - 1 in B:
            C = plus(C, B[len(C) - 1], -C[-1])
        if C:
            i = len(C) - 1
            B[i] = [v * pow(C[-1], -1, P) % P for v in C]
            pivots.append((indices, i, C[-1]))
    return B, pivots


V, T = propagate()
B, lead = basis([[1]] + V)
print("register degree bounds", [len(y) - 1 for y in V])
print("reduced pivots and leading coefficients", [(j, c) for _, j, c in lead])
J, pv = basis(T[1:])
print("parameters", n, "degree", len(T[0]) - 1, "leading", T[0][-1], "rank", len(J))
print(
    "unused zero-based parameter indices", sorted(set(range(n)) - {j for j, _, _ in pv})
)
for i, j, a, b in [(7, 8, 28, 24), (10, 11, 60, 56)]:
    block = [[V[v][z] for z in (a, b)] for v in (i, j)]
    det = (block[0][0] * block[1][1] - block[0][1] * block[1][0]) % P
    print(i, j, "top 2x2 block", a, b, block, "det", det)
    if det != (218 if i == 7 else 14):
        raise ArithmeticError
if sorted(J) != list(range(129)) or len(T[0]) != 129:
    raise ArithmeticError

if [v for _, v, _ in lead] != [0, 1, 2, 4, 8, 12, 16, 32, 28, 24, 64, 60, 56, 128]:
    raise ArithmeticError
if (
    n != 131
    or T[0][-1] != 135
    or sorted(set(range(n)) - {j for j, _, _ in pv}) != [118, 119]
):
    raise ArithmeticError

for k in [5, 8, 11]:
    W = V[: k + 1]
    r0 = next(i for i, U in enumerate(W) if len(U) == max(map(len, W)))
    print("cut", k)
    C = [mul(a, b) for i, a in enumerate(W) for b in W[i:]]
    R0 = basis(C)[0]
    print("pairs", len(R0), len(C))
    A = []
    G = []
    for j, U in enumerate(W):
        A = plus(A, U, 1 + 5 * j * j + 7 * j**3)
        G = plus(G, U, 7 + 7 * j**2 + 11 * j**3)
    T = basis([[1]] + W + [mul(B, Y) for Y in [A, G] for B in W])[0]
    print("lead A G", len(A) - 1, len(G) - 1, "s", len(T) - len(W) - 2)

    if len(R0) != {5: 21, 8: 44, 11: 77}[k]:
        raise ArithmeticError
    if len(T) - len(W) - 2 != 2 * k:
        raise ArithmeticError
    if len(A) != len(G) or len(A) != len(W[r0]):
        raise ArithmeticError
print("PASS")
