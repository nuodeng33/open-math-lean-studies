"""Independent polynomial reconstruction of the two eight-equation charts."""

import perturb
import triple as cert
from cover import Dual
from flint import fmpq as Q
from flint import fmpq_mpoly_ctx as Ring

if not __debug__:
    raise RuntimeError("Keep assertions enabled")


def check(mode):
    ring = Ring.get(["G", "J", "U", "V", "f", "L", "d", "K", "A", "C", "e"])
    G, J, U, V, f, L, d, K, A, C, e = ring.gens()
    one = ring.constant(1)
    q = Q(1, 2)
    T = {12: one, 10: d, 9: f, 8: L, 7: 2 * d * f, 6: U, 5: V, 4: G, 3: J}

    def square(poly, i):
        return sum(x * poly.get(i - j, 0) for j, x in poly.items())

    B = {i: square(T, 16 + i) for i in range(9)}
    B[0] -= K / 4

    def remainder(i):
        return square(T, i) - K * square(B, i) / 4

    w = -remainder(15)

    def F(i):
        return remainder(i) + w * {15: one, 14: A, 13: C}.get(i, 0)

    for i in (14, 13, 12):
        T[i - 12] = -F(i) / 2
    assert all(not F(i) for i in range(12, 16))
    # Recover the template coefficients via M=X^16+KB/2.
    M = {i: K * B[i] / 2 for i in B}
    a, b = -d, -f
    D, E = d - a, f - b
    R = T[7] - a * E - b * D
    mu = -a * d
    H6 = -b * f - d * mu
    H5 = -a * T[7] - f * mu
    H3 = M[7] - T[7] * mu - a * H5 - b * H6
    p = U - H6 - L * D
    v = V - H5 - L * E
    h = J - H3 - L * R
    k = h - (2 * E - f) * p - (2 * D - d) * v
    l6, l5, l3 = [F(i) - F(8) * c for i, c in zip((6, 5, 3), (D, E, R), strict=True)]
    expected = [F(i) for i in (11, 10, 9, 7)] + [
        2 * v * l6 - F(8) * k,
        p * l5 - v * l6,
        p * l3 - h * l6 if mode == "s" else v * l3 - h * l5,
        w * K - e,
    ]
    z = list(ring.gens()[:8])
    rows, guards0 = perturb.system(
        z, [A, C, e], mode, {**dict.fromkeys(range(15), 0), 16: one}, {}, q
    )
    assert rows == expected and guards0 == [p if mode == "s" else v, w]
    variables = [Dual(x, [int(i == j) for j in range(8)]) for i, x in enumerate(z)]
    got, guards = cert.eqs(variables, [A, C, e], mode, half=q)
    assert len(got) == 8 and len(guards) == 2
    for f0, P in zip(
        got + guards, expected + [p if mode == "s" else v, w], strict=True
    ):
        assert f0.x == P
        assert f0.v == [P.derivative(i) for i in range(8)]
    print(mode, "convolution, pivots, eight rows, guards and all derivatives verified")


if __name__ == "__main__":
    check("s")
    check("v")
