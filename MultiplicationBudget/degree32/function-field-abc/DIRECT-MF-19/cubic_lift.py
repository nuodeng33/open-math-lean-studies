"""Check exact upper coefficients of the B lift before taking either limit."""

import sympy as sp

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")


def check():
    z, A, B, C, u, v, c7, gamma = sp.symbols("z A B C u v c7 gamma")
    a, b, c, d, e, i, j, k, l, m, n, p, w, g, r = sp.symbols(
        "a b c d e i j k l m n p w g r"
    )
    t = z**4 + A * z**2 + B * z + C
    D = (
        t**2
        + d * t
        + e
        + u * z * (p + k * t)
        + v * z**2 * (w + n * t)
        + u * v * z**3 * g
    )
    P = (
        t**3
        + a * t**2
        + b * t
        + c
        + u * z * (i + j * t - k * t**2 / 2)
        + v * z**2 * (l + m * t - n * t**2 / 2)
        + u * v * z**3 * (r + (g - 3 * k * n) * t)
    )
    Y = t**8 + c7 * t**7 + gamma * u * v * z**3 * t**6

    def top(f, degree):
        poly = sp.Poly(f, z)
        assert poly.degree() == degree and poly.LC() == 1
        return [poly.nth(degree - h) for h in range(6)]

    def div(y0, p0):
        out = []
        for i0, c0 in enumerate(y0):
            out.append(
                sp.expand(c0 - sum(p0[j0] * out[i0 - j0] for j0 in range(1, i0 + 1)))
            )
        return out

    Td, Tp, Ty = top(D, 8), top(P, 12), top(Y, 32)
    assert not (Td[1] or Tp[1] or Ty[1])
    L2, L1 = Tp[2] - Td[2], Tp[3] - Td[3]
    assert sp.expand(Tp[5] - Td[5] - Td[2] * L1 - Td[3] * L2) == 0
    guard = Td[5] - Td[2] * L1 - Td[3] * L2 + 2 * L1 * L2
    assert sp.expand(guard - u * v * (g + 15 * k * n / 2)) == 0

    # Above degree six in W one only needs the six highest coefficients.
    Tw = div(div(Ty, Tp), Td)
    q = a + d / 2 - c7 / 2 - 3 * (n * v) ** 2 / 8
    form = t**3 + (a - 2 * q) * t**2 - (u * z * k + v * z**2 * n) * t**2 / 2
    form += (g - 3 * k * n + gamma - 3 * g + 15 * k * n / 2) * u * v * z**3 * t
    assert all(not sp.expand(s0 - s1) for s0, s1 in zip(Tw, top(form, 12)))
    print("Physical division, both upper carries, the flag and the guard checked.")


if __name__ == "__main__":
    check()
