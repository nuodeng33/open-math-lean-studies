"""Variable T in the B/C quartic chart and the smaller B chart."""

import sympy as sp

from b_quartic_small import diagram, pivots

if not __debug__:
    raise RuntimeError("Enable assertions.")

j, k, l, t = sp.symbols("j k l t")
L = j**4
ep = j * k * l
h0, ae, be, ce = sp.symbols("h0 ae be ce")
p, m, K, U, rho = sp.symbols("p m K U rho")
chi = h0 * ep**63 * l**12
F = [1, ep**29 * l**4, ep**34 * l**8, chi]


def reduce_terms(A, B):
    out = [sp.Integer(0)] * 7
    for i, u in enumerate(A):
        for n, v in enumerate(B):
            out[i + n] += u * v
    for r in (6, 5, 4):
        out[r - 4] += (t - ce * ep**12) * out[r]
        out[r - 3] -= be * ep**9 * out[r]
        out[r - 2] -= ae * ep**6 * out[r]
    return out[:4]


def quotient(f, unit, keep):
    (((a0, b0, c0), den),) = sp.Poly(unit, j, k, l).terms()
    ans = sp.Integer(0)
    for (a, b, c), v in sp.Poly(f, j, k, l).terms():
        if not v:
            continue
        assert a >= a0 and b >= b0 and c >= c0, (unit, f, a, b, c)
        if keep(a - a0, b - b0):
            ans += v * k ** (b - b0) * l ** (c - c0) / den
    return ans


def sources():
    # The extra factor l^(4*i) belongs to the i-th residue.
    for i in range(4):
        for n in range(4):
            A = [0] * 4
            B = [0] * 4
            A[i] = F[i]
            B[n] = F[n]
            for r, c in enumerate(reduce_terms(A, B)):
                if not c:
                    continue
                assert i + n >= r
                top = quotient(c, F[r], lambda a, b: b == 0)
                expected = 0
                if i == 0 or n == 0:
                    expected = 1
                if i + n == 3 and i * n:
                    expected = 1 / h0
                assert sp.cancel(top - expected) == 0, (i, n, r, c, top)


def targets():
    def var(i, n):
        return sp.Symbol(f"s{i}_{n}")

    S = [
        t**4 + sum(var(0, n) * ep ** (48 - 12 * n) * t**n for n in range(3)),
        sum(var(1, n) * ep**i * t**n for n, i in enumerate([45, 33, 40])),
        sum(var(2, n) * ep**42 * t**n for n in range(3)),
        chi * (3 * t**2 + (p + ep**12 * var(3, 1)) * t + m + ep**12 * var(3, 0)) / 2,
    ]
    Y = reduce_terms(S, S)
    for i in range(3):
        Y[i] += sum(
            sp.Symbol(f"R{i}_{n}") * ep ** (96 - 3 * i - 12 * n) * t**n
            for n in range(4)
        )
    Y[3] += (
        chi * (L * K * t**3 + (L**2 * U + ep**12 * var(3, 2)) * t**2)
        + ep**75 * rho * t
        + ep**87 * var(3, 3)
    )
    Y[0] -= t**8
    for i, (lo, hi) in enumerate([(2, 7), (1, 7), (1, 7), (0, 6)]):
        p0 = sp.Poly(Y[i], t)
        assert p0.degree() <= hi
        for n in range(lo, hi + 1):
            exponent = max(0, [8, 6, 6, 4][i] - n)
            f = p0.nth(n)
            active = quotient(f, F[i] * L**exponent, lambda a, b: a == 0)
            large = quotient(f, F[i], lambda a, b: b == 0)
            j0 = k0 = 0
            if i == 1 and n == 5:
                j0 = 2 * k**4 * var(1, 1)
            if i == 2 and n == 4:
                j0 = 2 * k**8 * var(2, 0)
            if i == 3:
                lin = k**12 * (rho + 2 * var(1, 1) * var(2, 0)) / h0
                j0 = [0, lin, U, K, m, p, 3][n]
                k0 = [0, 0, U, K, m, p, 3][n]
            assert sp.expand(active - j0) == sp.expand(large - k0) == 0, (
                i,
                n,
                active,
                large,
            )
            den = F[i] * L**exponent
            quotient(f - active * den, den * j**4, lambda a, b: False)
            if i == 1:
                free = f.subs(var(1, 1), 0)
                quotient(free, den * j**8, lambda a, b: False)
                quotient(f - free, den * k**4, lambda a, b: False)
            if i == 3 and n == 0:
                quotient(f, den * j**8, lambda a, b: False)


if __name__ == "__main__":
    sources()
    targets()
    diagram()
    pivots()
    print("Variable-T target and source powers, both limits and B pivots verified.")
