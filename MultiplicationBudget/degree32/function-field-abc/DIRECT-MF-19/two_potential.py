"""Frobenius test for every fixed linear readout on a high A fiber.

Python 3.10+, standard library, with assertions. All series live in
F_p[t6,t5,t3]/(t6,t5,t3)^6. The cubic test uses only orders 0 through 3.
"""

from itertools import combinations_with_replacement, product
from math import comb

ORDER = 5
SLOTS = [3, *range(5, 31)]
INDEX = [
    a for k in range(ORDER + 1) for a in product(range(k + 1), repeat=3) if sum(a) == k
]
IX = {a: i for i, a in enumerate(INDEX)}
SIZE = len(INDEX)
PRODUCTS = [
    (i, j, IX[tuple(u + v for u, v in zip(a, b))])
    for i, a in enumerate(INDEX)
    for j, b in enumerate(INDEX)
    if sum(a) + sum(b) <= ORDER
]
DERIVATIVES = [
    [
        (i, IX[tuple(a[k] - int(k == l) for k in range(3))], a[l])
        for i, a in enumerate(INDEX)
        if a[l]
    ]
    for l in range(3)
]


class Jet:
    def __init__(self, t=0):
        self.z = t if isinstance(t, list) else [t % p] + [0] * (SIZE - 1)

    def __add__(self, t):
        if isinstance(t, Jet):
            return Jet([(x + y) % p for x, y in zip(self.z, t.z)])
        z = self.z.copy()
        z[0] = (z[0] + t) % p
        return Jet(z)

    __radd__ = __add__

    def __neg__(self):
        return Jet([(-x) % p for x in self.z])

    def __sub__(self, t):
        return self + (-t)

    def __rsub__(self, t):
        return -self + t

    def __mul__(self, t):
        if not isinstance(t, Jet):
            return Jet([x * t % p for x in self.z])
        z = [0] * SIZE
        for i, j, k in PRODUCTS:
            z[k] += self.z[i] * t.z[j]
        return Jet([x % p for x in z])

    __rmul__ = __mul__

    def inv(self):
        u = pow(self.z[0], -1, p)
        v = 1 - self * u
        x = Jet(u)
        for _ in range(ORDER):
            x = u + x * v
        assert (self * x).z == Jet(1).z
        return x

    def grad(self):
        out = []
        for terms in DERIVATIVES:
            z = [0] * SIZE
            for i, j, m in terms:
                z[j] = m * self.z[i] % p
            out.append(Jet(z))
        return out


def plus(*args):
    x = {}
    for a in args:
        for k, w in a.items():
            x[k] = x.get(k, 0) + w
    return x


def scale_poly(a, t):
    return {k: v * t for k, v in a.items()}


def mul(a, b):
    x = {}
    for i, v in a.items():
        for j, w in b.items():
            x[i + j] = x.get(i + j, 0) + v * w
    return x


def output(x):
    """Direct ordered A map, J14 section 2. Coefficients are integers or jets."""
    (
        A,
        B,
        chi,
        d,
        f,
        t6,
        t5,
        t3,
        a,
        b,
        o,
        h,
        v8,
        v6,
        v5,
        v4,
        v3,
        v2,
        v1,
        v0,
        q,
        j,
        n4,
        n2,
        n1,
        r,
        s,
    ) = x
    D = {8: 1, 6: A, 5: B, 3: chi}
    T = {12: 1, 10: d, 9: f, 7: chi + A * f + B * d - 2 * A * B, 6: t6, 5: t5, 3: t3}
    W = {8: v8, 6: v6, 5: v5, 4: v4, 3: v3, 2: v2, 1: v1, 0: v0}
    M = plus(mul(plus(T, scale_poly(D, o)), {4: 1, 2: a, 1: b}), scale_poly(T, h), W)
    N = plus(scale_poly(T, q), scale_poly(D, j), {4: n4, 2: n2, 1: n1})
    y = plus(mul(M, M), scale_poly(mul(N, N), -1), scale_poly(T, r), scale_poly(D, s))
    return [y[i] for i in SLOTS]


def eliminate(rows, width):
    R = [list(row) for row in rows]
    rank = 0
    for j in range(width):
        k = next((i for i in range(rank, len(R)) if R[i][j] % p), None)
        if k is None:
            continue
        R[k], R[rank] = R[rank], R[k]
        u = pow(R[rank][j], -1, p)
        R[rank] = [a * u % p for a in R[rank]]
        for k in range(len(R)):
            if k != rank:
                u = R[k][j]
                R[k] = [(a - u * b) % p for a, b in zip(R[k], R[rank])]
        rank += 1
    return rank, R


def inverse_jets(x):
    y = output(x)
    # Each column of the original differential by exact interpolation.
    # Total degree <= 8, so the nodes 0 through 8 suffice.
    columns = []
    for j in range(27):
        col = [0] * 27
        for m in range(1, 9):
            z = x.copy()
            z[j] += m
            u = (-1) ** (m - 1) * comb(8, m) * pow(m, -1, p)
            for i, v in enumerate(output(z)):
                col[i] += (v - y[i]) * u
        columns.append([v % p for v in col])
    rank, augmented = eliminate(
        [
            list(row) + [int(i == j) for j in range(27)]
            for i, row in enumerate(zip(*columns))
        ],
        27,
    )
    assert rank == 27
    inverse = [row[27:] for row in augmented]
    target = [Jet(t) for t in y]
    for i, slot in enumerate((6, 5, 3)):
        target[SLOTS.index(slot)].z[i + 1] = 1
    src = [Jet(t) for t in x]
    for k in range(1, ORDER + 1):
        residual = [a - b for a, b in zip(target, output(src))]
        for i, a in enumerate(INDEX):
            if sum(a) == k:
                for j, v in enumerate(src):
                    v.z[i] = sum(w.z[i] * s for w, s in zip(residual, inverse[j])) % p
    assert all(a.z == b.z for a, b in zip(target, output(src)))
    return src, target


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def cross(a, b):
    return [a[i - 2] * b[i - 1] - a[i - 1] * b[i - 2] for i in range(3)]


def add(*vv):
    return [sum(a) for a in zip(*vv)]


def scale(a, v):
    return [a * x for x in v]


def det(a, b, c):
    return dot(cross(a, b), c)


def test():
    x = [(i * i + 2 * i - 3) * pow(37, -1, p) % p for i in range(1, 28)]
    v, y = inverse_jets(x)
    a, b, q, j, r, s = [v[i] for i in (8, 9, 20, 21, 25, 26)]
    D = [Jet(1), *v[:3]]
    n = [2 * q * a * b, -q * b, -q * a, q]
    rho = s - r * j * q.inv()
    f = [y[SLOTS.index(i)] - rho * d for i, d in zip((8, 6, 5, 3), D)]
    dd = [d.grad() for d in D]
    df = [d.grad() for d in f]
    dn = [d.grad() for d in n]
    # Two consistency checks: df wedge dn sums to zero, and dn has rank 3.
    closed = add(*(cross(df[i], dn[i]) for i in range(4)))
    assert all(not any(v.z[: IX[(0, 0, ORDER)]]) for v in closed)
    angle = det(a.grad(), b.grad(), q.grad()).z[0]
    assert angle
    omega = add(*(scale(D[i], dn[i]) for i in range(4)))
    curl = add(*(cross(dd[i], dn[i]) for i in range(4)))
    contact = dot(omega, curl)
    t = contact.inv()
    # Coefficients of the Reeb vector in the four coefficients of ell.
    R = [
        scale(t, add(scale(D[i], curl), scale(-1, cross(dd[i], omega))))
        for i in range(4)
    ]
    assert all(dot(w, omega).z[0] == d.z[0] for w, d in zip(R, D))
    cubic = {a: Jet() for a in combinations_with_replacement(range(4), 3)}
    for i, j in product(range(4), repeat=2):
        g = dot(R[i], df[j]).grad()
        for k in range(4):
            cubic[tuple(sorted((i, j, k)))] += det(df[k], g, omega)
    rows = list(zip(*(v.z for v in cubic.values())))
    ranks = []
    for k in range(ORDER - 1):
        cut = [r for r, a in zip(rows, INDEX) if sum(a) <= k]
        ranks.append(eliminate(cut, 20)[0])
    assert len(cut) == 20 and ranks == [1, 4, 10, 20]
    return angle, contact.z[0], ranks


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    for p in (1009, 65521):
        print(p, *test())
