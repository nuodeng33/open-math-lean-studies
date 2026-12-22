"""Standalone interval certificates for the four possible ties in the degree-32 comparison.
Requires python-flint. No input other than the accompanying integer seeds.
"""

from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

from flint import arb, arb_mat, arb_poly, ctx

if not __debug__:
    raise RuntimeError("enable assertions")
ctx.prec = 256
n = 27
slots = [3, *range(5, 31)]
identity = arb_mat([[int(i == j) for j in range(n)] for i in range(n)])
Z = arb_poly([0, 1])
RADIUS = arb(2) ** -48
ORDER = 20
MAXDEPTH = 9


class Form:
    """Polynomials in X and 27 scalars, before taking the odd part."""

    def __init__(self, terms):
        self.terms = terms

    def __add__(self, y):
        t = defaultdict(int, self.terms)
        for key, a in y.terms.items():
            t[key] += a
        return Form(dict(t))

    def __sub__(self, y):
        return self + Form({k: -a for k, a in y.terms.items()})

    def __mul__(self, y):
        t = defaultdict(int)
        for (i, I), a in self.terms.items():
            for (j, J), b in y.terms.items():
                t[i + j, tuple(sorted(I + J))] += a * b
        return Form(dict(t))

    def row(self, i, odd):
        return {
            I: a
            for (j, I), a in self.terms.items()
            if a and j == i and sum(k in odd for k in I) == i % 2
        }


def chart(tag):
    def X(i):
        return Form({(i, ()): 1})

    z = [Form({(0, (i,)): 1}) for i in range(n)]

    def lin(start, rows):
        return sum((z[j] * X(i) for j, i in enumerate(rows, start)), Form({}))

    if tag == "A":
        a, b, w, d, e = z[:5]
        H = X(8) + lin(0, [6, 5, 3])
        T = X(12) + lin(3, [10, 9, 6, 5, 3])
        odd = {1, 2, 4, 6, 7, 9, 14, 16, 18, 24}
    else:
        a, b, w, d, e = z[0], z[1], z[3], z[7], z[8]
        H = X(8) + lin(0, [6, 5, 4, 3, 2, 1, 0])
        T = X(12) + lin(7, [10, 9, 8, 6, 5, 4, 3, 2, 1, 0])
        odd = {1, 3, 5, 8, 11, 13, 15, 20, 24}
    T = T + X(7) * (w + a * (e - b) + b * (d - a))

    def guard(k, l):
        return w - a * l - b * k + k * l + k * l

    guards = [b, guard(d - a, e - b)]
    if tag == "A":
        M = (
            (T + H * z[10]) * (X(4) + lin(8, [2, 1]))
            + T * z[11]
            + lin(12, [8, 6, 5, 4, 3, 2, 1, 0])
        )
        N = T * z[20] + H * z[21] + lin(22, [4, 2, 1])
        Y = (M + N) * (M - N) + T * z[25] + H * z[26]
        guards.extend([z[9], z[20], guard(z[8], z[9])])
    else:
        U = H * z[17] + lin(18, [4, 2, 1])
        V = lin(22, [4, 2, 1, 0])
        if tag == "B":
            J = U + z[21]
            Y = (H * (T - J) + V) * (T + J) + H * z[26]
        else:
            assert tag == "C"
            Y = H * ((T + U) * (T - U) + H * z[21] + V) + T * z[26]
        guards.append(z[17])
    return [Y.row(i, odd) for i in slots], [
        {I: a for (j, I), a in g.terms.items() if a} for g in guards
    ]


def linearize(F):
    D = [[{} for _ in range(n)] for f in F]
    for row, f in zip(D, F):
        for m, a in f.items():
            for i in set(m):
                q = list(m)
                q.remove(i)
                row[i][tuple(q)] = a * m.count(i)
    return D


def operations(x):
    @lru_cache(None)
    def mon(m):
        if not m:
            return 1
        if len(m) == 1:
            return x[m[0]]
        return mon(m[:-1]) * x[m[-1]]

    def op(p):
        return sum((mon(m) * a for m, a in p.items()), x[0] * 0)

    return op


def vector(y):
    return arb_mat([[t] for t in y])


def norm(A):
    return max(sum(abs(t) for t in row).upper() for row in A.tolist())


def valueNorm(x):
    return max(abs(t).upper() for t in x)


def correction(x, F, D, target):
    op = operations(x)
    y = vector([op(f) - r for f, r in zip(F, target, strict=True)])
    J = arb_mat([[op(g) for g in row] for row in D])
    return J.solve(y).entries()


def norm1(p):
    return sum((abs(t) for t in p.coeffs()), arb(0)).upper()


def rational(t):
    return arb(t.numerator) / t.denominator


def endpoint(P, s):
    return [p(arb(s)) for p in P]


def propagate(F, D, T0, T1, guess):
    """Propose a Taylor polynomial on [-1,1]. The final residual is recomputed."""
    q = guess
    for it in range(10):
        dx = correction(q, F, D, T0)
        q = [(a - b).mid() for a, b in zip(q, dx, strict=True)]
        if valueNorm(dx) < arb(2) ** -120:
            break
        if not valueNorm(dx) < 10:
            return
    else:
        return
    op = operations(q)
    B0 = arb_mat([[op(g) for g in row] for row in D]).inv().mid()
    P = [arb_poly([t]) for t in q]
    for k in range(1, ORDER + 1):
        op = operations(P)
        b = [op(g)[k] for g in F]
        if k == 1:
            b = [a - c for a, c in zip(b, T1, strict=True)]
        coeff = (-(B0 * vector(b))).mid().entries()
        if not valueNorm(coeff) < 20:
            return
        P = [a + c * Z**k for a, c in zip(P, coeff, strict=True)]
    op = operations(P)
    err = [op(f) - r - s * Z for f, r, s in zip(F, T0, T1, strict=True)]
    err = max(norm1(p) for p in err)
    bound = max(norm1(p) for p in P) + RADIUS
    # The infinity-norm Hessian bound on the entire radius-RADIUS tube.
    L = max(
        arb(
            sum(
                abs(c) * len(m) * (len(m) - 1) * bound ** (len(m) - 2)
                for m, c in f.items()
                if len(m) >= 2
            )
        ).upper()
        for f in F
    )
    if not norm(B0) * err < RADIUS / 8:
        return
    # A variable preconditioner. All residual and Jacobian polynomials
    # are evaluated at full degree. Only the proposed inverse is truncated.
    J = [[op(g) for g in row] for row in D]
    Jdeg = max(q.degree() for row in J for q in row)
    mats = [arb_mat([[q[k] for q in row] for row in J]) for k in range(ORDER + 1)]
    M = [B0]
    defects = norm(identity - B0 * mats[0])
    for k in range(1, ORDER + 1):
        S = sum((M[j] * mats[k - j] for j in range(k)), identity * 0)
        M.append((-(S * B0)).mid())
        defects += norm(S + M[k] * mats[0])
    # Sum the norms of the remaining coefficients of M J by rows.
    tail = [arb(0)] * (ORDER + 1)
    heaps = [arb(0)] * n
    for k in range(Jdeg, 0, -1):
        for i, row in enumerate(J):
            heaps[i] += sum(abs(q[k]) for q in row)
        if k <= ORDER + 1:
            tail[k - 1] = max(v.upper() for v in heaps)
    defects += sum(norm(M[j]) * tail[ORDER - j] for j in range(ORDER + 1))
    B = sum(norm(q) for q in M)
    if B * err < RADIUS / 8 and defects + B * L * RADIUS < arb(1) / 2:
        return P


def check(line, verbose=False):
    l, tag, *data = line.split()
    ell = int(l)
    h, fixed, beta, sig, *center = map(int, data)
    assert (
        ell in (3, 5, 7, 9)
        and 0 <= h < n
        and len(center) == n
        and beta != 0
        and sig in (-1, 1)
    )
    F0, guards = chart(tag)
    free = slots.index(32 - ell - 2)
    power = slots.index(32 - 3 * ell)
    low = slots.index(29)
    F = F0.copy()
    F[free] = {(h,): 1}
    D = linearize(F)

    def target(t):
        values = [arb(0)] * n
        values[free] = arb(fixed) / 10**14
        values[power] = arb(1)
        values[low] = rational(t) * beta / 10**14
        return values

    guess = [arb(t) / 10**14 for t in center]
    count = 0

    def arc(left, right, depth):
        nonlocal guess, count
        mid = (left + right) / 2
        slope = [arb(0)] * n
        slope[low] = rational((right - left) / 2) * beta / 10**14
        try:
            P = propagate(F, D, target(mid), slope, guess)
        except (ArithmeticError, ZeroDivisionError, ValueError):
            P = None
        if P is None:
            assert depth < MAXDEPTH
            arc(left, mid, depth + 1)
            arc(mid, right, depth + 1)
            return
        begin = endpoint(P, -1)
        if count:
            assert (
                valueNorm([a - b for a, b in zip(begin, guess, strict=True)])
                < RADIUS / 2
            )
        else:
            op = operations([q + arb(0, RADIUS) for q in begin])
            assert op(F0[free]) * sig < 0
            assert all(abs(op(f)) > 0 for f in guards)
        count += 1
        guess = endpoint(P, 1)
        if verbose:
            print("  ", float(left), float(right), flush=True)

    arc(Fraction(1), Fraction(0), 0)
    op = operations([q + arb(0, RADIUS) for q in guess])
    assert op(F0[free]) * sig > 0
    print(
        "pair",
        ell,
        "chart",
        tag,
        "beta sign",
        1 if beta > 0 else -1,
        "other sign",
        sig,
        "pieces",
        count,
        flush=True,
    )
    return ell, 1 if beta > 0 else -1, sig


if __name__ == "__main__":
    data = (
        Path(__file__)
        .with_name("paired-odd-seeds.txt")
        .read_text(encoding="ascii")
        .splitlines()
    )
    expect = sorted(
        [(e, i, j) for e in (5, 9) for i in (-1, 1) for j in (-1, 1)]
        + [(3, 1, 1), (3, -1, -1), (7, 1, 1), (7, 1, -1)]
    )
    assert sorted(check(row) for row in data) == expect
    print("PASS: all twelve arcs, preconditioned Taylor bounds.")
