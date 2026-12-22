"""Arb verification of both even base and linear odd perturbation.

The coefficient ring in the calculation is R[X, eps]/(eps^2-tau).
The first pass fixes tau=0. The last allows a small real interval about 0.
All derivatives use reverse propagation in the same commutative ring.
"""

from pathlib import Path

from flint import arb, arb_mat, arb_poly, ctx, fmpq_mpoly_ctx

if not __debug__:
    raise RuntimeError("Use assertions")
BAND = 80
FIXED = 24
ctx.prec = 352


class Tape:
    def __init__(self, tau):
        self.tau = tau
        self.items = []

    def node(self, value, *incoming):
        result = Node(self, value)
        self.items.append((result, incoming))
        return result

    def scalar(self, z):
        return self.node(arb_poly([z]))

    def reduce(self, poly):
        # Both inputs have degree below 2*BAND, one reduction suffices.
        return poly.truncate(2 * BAND) + poly.right_shift(2 * BAND) * self.tau

    def reverse(self, y):
        y.adj = arb_poly([1])
        for output, inputs in reversed(self.items):
            for x, weight in inputs:
                x.adj += self.reduce(output.adj * weight)


class Node:
    def __init__(self, tape, value):
        self.tape = tape
        self.p = value
        self.adj = arb_poly([])

    def __add__(self, b):
        return self.tape.node(self.p + b.p, (self, 1), (b, 1))

    def __sub__(self, b):
        return self.tape.node(self.p - b.p, (self, 1), (b, -1))

    def __mul__(self, b):
        return self.tape.node(self.tape.reduce(self.p * b.p), (self, b.p), (b, self.p))

    def inv(self):
        assert self.p.degree() == 0 and 0 not in self.p[0]
        v = 1 / self.p[0]
        return self.tape.node(arb_poly([v]), (self, -v * v))

    def sqrt(self):
        assert self.p.degree() == 0 and self.p[0] > 0
        v = self.p[0].sqrt()
        return self.tape.node(arb_poly([v]), (self, 1 / (2 * v)))


def check_prefix():
    # Ordinary (non-infinitesimal) parameter t, with all denominators cleared.
    x, h, a, b, v, w, e, j, m, t = fmpq_mpoly_ctx.get(
        ("x", "h", "a", "b", "v", "w", "e", "j", "m", "t")
    ).gens()
    d = a - h
    alpha = (h + 1) / 2
    gamma = (h - 1) / 2
    beta = alpha * v - w
    delta = w - gamma * v
    Q = x**4
    S = x**2
    L = t * x
    H = (
        (Q + alpha * S + beta * L) * (Q + gamma * S + delta * L)
        - alpha * gamma * Q
        - t**2 * beta * delta * S
    )
    assert H == x**8 + h * x**6 + v * t * x**5 + w * t * x**3
    den = (h - 2 * d) * e + d * v - w
    first = b + d * h**2 - t**2 * v * e
    second = j - d * w + d * h * v
    # u, V, s below denote numerators over den.
    u = m - e * first - d * second + d * h * w
    V = den * first + (h - d) * u
    s = den * second + (v - e) * u
    T = (
        (den * H + u * Q + V * S + s * L) * (Q + d * S + e * L)
        - (den * d * h + u) * H
        - (d * V + den * t**2 * w * e) * Q
        - t**2 * s * e * S
    )
    assert T == den * (
        x**12
        + a * x**10
        + t * (v + e) * x**9
        + t * (w + d * v + h * e) * x**7
        + b * x**6
        + t * j * x**5
        + t * m * x**3
    )
    print("Ordinary polynomial identities for H,T verified at arbitrary t.")


def evaluate(z, tau=0):
    n = len(z) + 1
    assert n in (44, 56)
    ne = 31 if n == 44 else 41
    tape = Tape(tau)
    t2 = tape.scalar(tau)
    q = [tape.scalar(x) for x in z]
    one, half, quarter = [tape.scalar(x) for x in (1, 0.5, 0.25)]
    X = tape.node(arb_poly([0, 1]))
    eps = tape.node(arb_poly([0] * BAND + [1]))
    L = eps * X
    S = X * X
    Q = S * S
    h, a, b = q[:3]
    v, w, e, j, m = q[ne : ne + 5]
    # Third gate, with the quadratic cross term removed.
    alpha = (h + one) * half
    gamma = (h - one) * half
    beta = alpha * v - w
    delta = w - gamma * v
    H = (
        (Q + alpha * S + beta * L) * (Q + gamma * S + delta * L)
        - alpha * gamma * Q
        - t2 * beta * delta * S
    )
    # Fourth gate. Its incoming scalars solve the two reductions at 5 and 3.
    d = a - h
    den = (h - d - d) * e + d * v - w
    first = b + d * h * h - t2 * v * e
    second = j - d * w + d * h * v
    u = (m - e * first - d * second + d * h * w) * den.inv()
    V = first + (h - d) * u
    s = second + (v - e) * u
    T = (
        (H + u * Q + V * S + s * L) * (Q + d * S + e * L)
        - (d * h + u) * H
        - (d * V + t2 * w * e) * Q
        - t2 * s * e * S
    )
    i, l = 3, ne + 5

    def row(basis):
        nonlocal i, l
        out = q[l] * L
        for f in basis:
            out = out + q[i] * f
            i += 1
        l += 1
        return out

    low = [H, Q, S]
    all_low = [T, *low, one]
    M = T + row(low)
    R = H + row(low[1:])
    N = row(low)
    K = row(low)
    assert i == 14
    root = q[i].sqrt()
    i += 1
    # The two original 12-by-12 products.
    p = (M + N + root * (R + K)) * (M - N + root * (R - K))
    p2 = (M + N - root * (R + K)) * (M - N - root * (R - K))
    A = half * (p + p2)
    B = quarter * (p - p2) * root.inv()
    F = A + row([B, *all_low])
    G = B + row(all_low)
    Y = F * G + row(all_low)
    if n == 56:
        D = T + row([*low, one])
        Y = Y * D + row([A, B, H, Q, S, one])
    assert (i, l) == (ne, n - 1)
    tape.reverse(Y)
    slots = [k + BAND * (k % 2) for k in range(n - 1)]
    t = [Y.p[k] for k in slots]
    assert 1 in Y.p[n] and 0 in Y.p[BAND + n - 1]
    for k in range(2 * BAND):
        deg = k % BAND
        if deg % 2 != k // BAND or deg > n:
            assert 0 in Y.p[k]
    y = arb_mat([[v - int(k == n - 5)] for k, v in enumerate(t)])
    J = arb_mat([[p.adj[k] for p in q] for k in slots])
    return y, J, den.p[0], u.p[0]


def deleted(A, n):
    return arb_mat(
        [
            [A[i, j] for j in range(A.ncols()) if j != FIXED]
            for i in range(n - 1)
            if i != n - 3
        ]
    )


def norm(A):
    return max(sum(abs(x) for x in row).upper() for row in A.tolist())


def verify(raw):
    n = len(raw) + 1
    z = [(arb(x) / 10**15).mid() for x in raw]
    assert z[FIXED] == (1 if n == 44 else -1)
    for _ in range(5):
        y, J, *_ = evaluate(z)
        step = deleted(J, n).solve(deleted(y, n)).entries()
        step.insert(FIXED, arb(0))
        z = [(a - b).mid() for a, b in zip(z, step, strict=True)]
    y, J, _, _ = evaluate(z)
    P = deleted(J, n).inv()
    R = J.inv()
    radius = arb(2) ** -88
    box = [a + arb(0, radius) for a in z]
    y2, J2, guard, u = evaluate(box)

    def loss(B, D):
        I = arb_mat([[int(i == j) for i in range(B.nrows())] for j in range(B.nrows())])
        return norm(I - B * D)

    error = norm(P * deleted(y, n))
    reduced = loss(P, deleted(J2, n))
    full = loss(R, J2)
    print("Degree", n)
    print(
        "kappa, guard, u, free odd row:",
        *(a.str(14) for a in [box[14], guard, u, y2[n - 3, 0]]),
    )
    print(
        "step, inverse norms, contraction norms:",
        *(a.str(7) for a in [error, norm(P), norm(R), reduced, full]),
    )
    assert box[14] > arb(1) / 2 and abs(guard) > arb(1) / 64 and abs(u) < 1
    assert arb(1) / 2 < y2[n - 3, 0] < 2
    assert error < arb(2) ** -300 and max(norm(P), norm(R)) < 2**14
    assert max(reduced, full) < arb(2) ** -47
    c = arb(768755845958566305325 if n == 44 else 1541101709195916071302) / 10**21
    print("c:", c.str(25))
    tau = arb(0, arb(2) ** -68)
    r = arb(2) ** -46
    target = arb(2) ** -62
    big = [v + arb(0, r) for v in z]
    _, DB, d, u = evaluate(big, tau)
    f, *_ = evaluate(z, tau)
    f[n - 3, 0] -= c
    q = loss(R, DB)
    err = norm(R * f)
    print("Finite step and contraction:", err.str(8), q.str(8))
    assert abs(d) > arb(1) / 64 and big[14] > arb(1) / 2 and abs(u) < 1
    assert q < arb(1) / 8 and err < r / 8
    assert err + norm(R) * target + r * q < r


if __name__ == "__main__":
    check_prefix()
    lines = Path(__file__).with_name("odd-flag-seeds.txt").read_text().splitlines()
    for line, n in zip(lines, (44, 56), strict=True):
        degree, direction, *raw = map(int, line.split())
        assert len(raw) == n - 1 and degree == n and direction == (1 if n == 44 else -1)
        verify(raw)
    print("PASS")
