"""Exact independent checks of the compactification, both signs and the slot factors."""

from flint import fmpq as Q
from flint import fmpq_mpoly_ctx
from flint import fmpq_poly as Poly

from nil_grades import rows
from quartic_power_check import W, model, slot
from shift_binomial import records, target
from shift_binomial_check import native_rhs


def scales(n, N, b):
    Z = N
    V = b * b
    H = N**2
    T = N**3
    E = [Z, V, b, Q(1)]

    def read(lst, out):
        return [z / out for z in lst]

    common = [V / Z, V / H, b / H, b**3 / T, b / Z, Q(1)]
    if n == 32:
        m = read([H, *E], T)
        return common + m + read(E, H) + m + read(E, N**5) + [1 / N**6]
    d = [H, *E[:-1]]
    v = [T, H, *E]
    return (
        common
        + read(d, T)
        + read(d[1:], H)
        + read(d, T)
        + read(d, H)
        + [1 / N**2, 1 / N]
        + read(v, N**6)
        + read(v, N**5)
        + [1 / N**8, 1 / N**9]
    )


def scaling(n):
    # Formal coordinates, with indeterminate 5 reserved for the coefficient
    # of slot n-5 divided by s. Two primes distinguish all monomial weights.
    ring = fmpq_mpoly_ctx.get(tuple(f"x{i}" for i in range(n - 7)))
    x = list(ring.gens())
    N, b = Q(2), Q(3)
    r = scales(n, N, b)
    assert len(r) == len(x) and all(r)
    r[5] = b**3 / N**2
    scaled = [z * f for z, f in zip(x, r, strict=True)]
    lead = x[5]
    x[5] = ring.constant(0)
    vals = model(x, (0, 0, 0), lead=lead)
    for j, p in zip(rows(n), vals, strict=True):
        assert p.compose(*scaled) == p * N ** (j // 4 - n // 4) * b ** (j % 4)
    assert r[0] * r[4] == r[5]
    if n == 44:
        assert r[21] == 1 / N**2
    print(
        "degree",
        n,
        "bihomogeneous rows",
        len(vals),
        "monomials",
        sum(len(p) for p in vals),
    )


def verify(n):
    # Read the profile directly from (1+X)^n instead of using binomials.
    poly = Poly([1, 1]) ** n
    s = {32: 3, 44: 4}[n]
    c = s * poly[n - 9] / poly[n - 5]
    total = 0
    for mode, cells in records(n).items():
        for lo, width, _ in cells:
            first = target(n, mode, lo, width)
            second = native_rhs(n, mode, lo, width)
            arg = Poly([2 * lo + width, width]) / 2**19
            for i, j in enumerate(rows(n)):
                t = Poly([])
                if j == 3:
                    t = Poly([mode]) if mode else 2 * arg - 1
                elif j % 4 == 3:
                    t = (
                        s
                        * poly[j]
                        / poly[n - 5]
                        * ((arg if mode else Poly([1])) / c) ** ((n - 5 - j) // 4)
                    )
                assert t.degree() <= 8
                res1 = sum(
                    abs(Q(int(first[i].p[slot(d, 0)]), int(W)) - t[d]) for d in range(9)
                )
                res2 = sum(abs(Q(second[9 * i + d], 2**96) - t[d]) for d in range(9))
                assert res1 <= Q(int(first[i].e), int(W)) and res2 <= Q(9, 2**96)
            total += 1
    print(
        "degree",
        n,
        "cells",
        total,
        "coefficient enclosures",
        total * len(rows(n)),
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for n in (32, 44):
        scaling(n)
        verify(n)
    print("PASS")
