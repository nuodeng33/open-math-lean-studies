"""Integer replay for the repeated degree-12 product extension.

Uses the Python standard library. Computations with float only propose
preconditioners. Every certificate inequality uses integer arithmetic.
"""

import json
import sys
from itertools import zip_longest
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions")


BITS = 192
S = 1 << BITS
ZERO, ONE = (0, 0), (S, 0)
RADIUS = S >> 70


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def neg(x):
    return -x[0], x[1]


def mul(x, y):
    a, b = x
    c, d = y
    v = a * c
    m = (v + S // 2) // S
    err = abs(v - m * S) + abs(a) * d + abs(c) * b + b * d
    return m, (err + S - 1) // S


class Chart:
    """The scalar graph retains the unreduced upper six rows at every step."""

    def __init__(self, k, fixed, augmented=False):
        self.k = k
        self.degree = 42 + 12 * k
        n = self.n = 45 + 13 * k + k * (k - 1) // 2
        self.active = [i for i in range(n) if i not in fixed]
        assert len(self.active) == self.degree + 1 + 3 * int(augmented)
        z, o = n, n + 1
        ops = self.ops = [None] * (n + 2)
        self.count = 0

        def op(t, i, j):
            if t == "*":
                if i == z or j == z:
                    return z
                if i == o:
                    return j
                if j == o:
                    return i
            elif j == z:
                return i
            elif t == "+" and i == z:
                return j
            ops.append((t, i, j))
            return len(ops) - 1

        def combine(A, B, t="+"):
            return [op(t, i, j) for i, j in zip_longest(A, B, fillvalue=z)]

        def scale(s, A):
            return [op("*", s, i) for i in A]

        def lin(pos, L):
            f = []
            for i, A in enumerate(L):
                f = combine(f, scale(pos + i, A))
            return f

        def prod(A, B):
            self.count += 1
            out = [z] * (len(A) + len(B) - 1)
            for i, u in enumerate(A):
                for j, v in enumerate(B):
                    out[i + j] = op("+", out[i + j], op("*", u, v))
            return out

        def diff(A, B):
            return prod(combine(A, B), combine(A, B, "-"))

        X = [z, o]
        X2 = prod(X, X)
        C = prod(X2, combine(X2, scale(0, X)))
        t = op("-", 1, 0)
        at = op("*", 0, t)
        v = op("+", 2, op("*", 0, at))
        B0 = prod(combine(C, scale(v, X)), combine(X2, scale(t, X)))
        T = combine(combine(B0, scale(at, C), "-"), scale(op("*", t, v), X2), "-")
        H = [[o], X, X2, C, T]
        D = diff(combine(T, lin(3, H[1:4])), lin(6, H[1:4]))
        for a in H[::-1]:
            D = combine(D, scale(D[len(a) - 1], a), "-")
        P = diff(combine(D, lin(9, H[1:])), lin(13, H[1:]))
        Q = diff(combine(D, lin(17, H[1:])), lin(21, H[1:]))
        W = H + [D]
        R = combine(Q, P, "-")
        F = combine(combine(P, scale(25, R)), lin(27, W))
        G = combine(scale(26, R), lin(33, W))
        Y = combine(prod(F, G), lin(39, W))
        self.high = R[19:] + Y[43:]
        V = W + [P, Q]
        old = []
        pos = 45 + 13 * k
        for i in range(k):
            j = 45 + 13 * i
            A = combine(D, lin(j, H))
            B = combine(lin(j + 5, V), lin(pos, old))
            pos += len(old)
            old.append(Y)
            Y = combine(prod(A, Y), B, "-" if i % 2 else "+")
            self.high.extend(Y[43 + 12 * (i + 1) :])
        assert pos == n and len(Y) == self.degree + 7 and self.count == k + 7
        self.out = Y[: self.degree + 1]
        self.low = V + old
        if augmented:
            assert k == 5
            self.out.extend(D[j] for j in (7, 8, 10))

    def evaluate(self, seed, radius):
        assert len(seed) == self.n
        vals = [(x, radius if i in self.active else 0) for i, x in enumerate(seed)]
        vals += [ZERO, ONE]
        for t, i, j in self.ops[self.n + 2 :]:
            a, b = vals[i], vals[j]
            vals.append(mul(a, b) if t == "*" else add(a, b if t == "+" else neg(b)))
        for j in self.high:
            m, r = vals[j]
            assert abs(m) <= r
        return vals

    def residual(self, vals):
        y = [vals[j] for j in self.out]
        y[self.degree] = add(y[self.degree], neg(ONE))
        return y

    def jacobian(self, vals):
        J = []
        for row in self.out:
            d = [ZERO] * len(self.ops)
            d[row] = ONE
            for j in range(row, self.n + 1, -1):
                v = d[j]
                if v == ZERO:
                    continue
                t, a, b = self.ops[j]
                if t == "*":
                    u, w = mul(v, vals[b]), mul(v, vals[a])
                else:
                    u, w = v, v if t == "+" else neg(v)
                d[a] = add(d[a], u)
                d[b] = add(d[b], w)
            J.append([d[i] for i in self.active])
        return J

    def residues(self, vals):
        n = len(self.low)
        assert n == 8 + self.k
        return [
            [vals[A[i]] if i < len(A) else ZERO for A in self.low] for i in range(n)
        ]


def approximate_inverse(J):
    n = len(J)
    A = [
        [m / S for m, r in row] + [float(j == i) for j in range(n)]
        for i, row in enumerate(J)
    ]
    for j in range(n):
        h = max(range(j, n), key=lambda i: abs(A[i][j]))
        A[h], A[j] = A[j], A[h]
        A[j] = [v / A[j][j] for v in A[j]]
        for i in range(n):
            if i != j:
                A[i] = [u - A[i][j] * v for u, v in zip(A[i], A[j])]
    return [[round(v * S) for v in row[n:]] for row in A]


def error(B, J):
    # B is an integer matrix. B/S is the proposed preconditioner.
    n = len(J)
    assert len(B) == n and all(len(row) == n for row in B + J)
    M = list(zip(*[[m for m, r in row] for row in J]))
    rowrad = [sum(r for m, r in row) for row in J]
    return max(
        sum(
            abs(sum(x * y for x, y in zip(row, col)) - int(i == j) * S * S)
            for j, col in enumerate(M)
        )
        + sum(abs(x) * r for x, r in zip(row, rowrad))
        for i, row in enumerate(B)
    )


def check(k, data, augmented=False):
    fixed, nums = data
    assert all(type(x) == int for x in fixed + nums)
    assert len(fixed) == len(set(fixed)) and all(0 <= j < len(nums) for j in fixed)
    graph = Chart(k, fixed, augmented)
    seed = [v << (BITS - 120) for v in nums]
    f = graph.residual(graph.evaluate(seed, 0))
    box = graph.evaluate(seed, RADIUS)
    J = graph.jacobian(box)
    B = approximate_inverse(J)
    q = error(B, J)
    e = max(
        abs(sum(x * m for x, (m, r) in zip(row, f)))
        + sum(abs(x) * r for x, (m, r) in zip(row, f))
        for row in B
    )
    low = graph.residues(box)
    rho = error(approximate_inverse(low), low)
    print(
        "products",
        graph.count,
        "degree",
        graph.degree,
        "residues",
        len(low),
        "q, e, rho < 2^",
        [a.bit_length() - 2 * BITS for a in (q, e, rho)],
        flush=True,
    )
    assert q << 10 < S * S and e << 80 < S * S and rho << 10 < S * S
    assert q + (e << 70) < S * S
    if augmented:
        reduced = [row[:5] + row[6:] for row in low[:12]]
        rho12 = error(approximate_inverse(reduced), reduced)
        print("twelve residues excluding D, rho12 < 2^", rho12.bit_length() - 2 * BITS)
        assert rho12 << 10 < S * S


if __name__ == "__main__" and sys.argv[1:] == ["--augmented"]:
    check(
        5,
        json.loads(Path(__file__).with_name("bridge_augmented.json").read_text()),
        True,
    )
    print("PASS")
elif __name__ == "__main__":
    assert not sys.argv[1:]
    rows = json.loads(Path(__file__).with_name("bridge_centers.json").read_text())
    assert len(rows) == 6
    for k, row in enumerate(rows):
        check(k, row)
    print("PASS")
