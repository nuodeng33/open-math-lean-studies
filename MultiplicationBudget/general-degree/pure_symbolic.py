"""Check the chart expressions with a formal polynomial coefficient domain.

The ideal arithmetic is used only for this identity test. It is independent
of any square or seed, and does not replace interval verification.
"""

import argparse
from types import FunctionType

from flint import fmpq_mpoly, fmpq_mpoly_ctx

import quartic_power_check as qp


def ideal_model(ring):
    # The two chart functions convert literal integers k to Form(W*k).
    # Bind a fresh copy of their globals for this formal specialization.
    class IsPolynomial(type):
        def __instancecheck__(cls, obj):
            return isinstance(obj, fmpq_mpoly)

    class Polynomial(metaclass=IsPolynomial):
        def __new__(cls, n):
            q, r = divmod(n, qp.W)
            assert not r
            return ring.constant(q)

    namespace = dict(vars(qp), Form=Polynomial)
    for f in (qp.model32, qp.model):
        namespace[f.__name__] = FunctionType(
            f.__code__, namespace, f.__name__, f.__defaults__
        )
    return namespace["model"]


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    ap = argparse.ArgumentParser()
    ap.add_argument("n", type=int, choices=(32, 44))
    n = ap.parse_args().n
    ring = fmpq_mpoly_ctx.get(
        ["U", "Z", "A", "B", "C"] + [f"p{i}" for i in range(n - 7)], ordering="lex"
    )
    U, Z, A, B, C, *x = ring.gens()
    x[5] = ring.constant(0)
    relation = U**4 - Z - A * U**2 - B * U - C
    s = 3 if n == 32 else 4
    h, b, j, k, v = x[:5]
    H = Z**2 + (h * U**2 + v * U) * Z + (2 * s - 1) * h * v * U**3 / (s - 1)
    T = (
        Z**3
        - (h * U**2 + v * U) * Z**2 / (s - 1)
        + (-h * v * U**3 / (s - 1) + b * U**2 + j * U) * Z
        + k * U**3
    )
    E = Z, U**2, U, ring.constant(1)

    def combine(start, base):
        return sum((x[start + i] * p for i, p in enumerate(base)), ring.constant(0))

    if n == 32:
        M = T + combine(6, [H, *E])
        K = H + combine(11, E)
        R = combine(15, [H, *E])
        V = combine(20, E)
        raw = K * (M * M - R * R + x[24]) + V * (M + R)
        slots = qp.SIXS
    else:
        P = T + combine(6, [H, *E[:3]])
        Q = H + combine(10, E[:3])
        R = combine(13, [H, *E[:3]])
        V = combine(17, [H, *E[:3]])
        J = (P - R) * (P + R) + x[21] * (Q - V) * (Q + V)
        K = ((P - R) * (Q + V) + (P + R) * (Q - V)) / 2
        F = J + x[22] * K + combine(23, [T, H, *E])
        G = K + combine(29, [T, H, *E])
        raw = F * G + x[35] * T + x[36] * H
        slots = qp.SLOTS
    direct = raw % relation
    active = ring.from_dict(
        {ex: c for ex, c in direct.terms() if ex[0] + 4 * ex[1] not in (0, 1, 2, 4)}
    )
    y, J = ideal_model(ring)(x, (A, B, C), True, zeta=1)
    coeffs = sum(
        (u * U ** (i % 4) * Z ** (i // 4) for i, u in zip(slots, y, strict=True)),
        Z ** (n // 4),
    )
    assert coeffs == active
    ids = [5 + j for j in range(len(x)) if j != 5]
    assert all(
        u.derivative(i) == q
        for u, row in zip(y, J, strict=True)
        for i, q in zip(ids, row, strict=True)
    )
    print(
        "Degree",
        n,
        "physical quotient terms",
        len(active),
        "Jacobian entries",
        len(y) ** 2,
        "terms",
        sum(len(v) for row in J for v in row),
    )
    print("PASS")


if __name__ == "__main__":
    main()
