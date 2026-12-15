"""Exact normal matrix and odd-input response at the two B13 base points."""

import sympy as S
from reduction import A, a, c, d, f, g, h, k, normalized, phi, psi, r, rows

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")


pstar = 48 * c**2 - 120 * c + 35


def red(expr):
    num, den = S.cancel(expr).as_numer_denom()
    return S.factor(S.rem(num * S.invert(den, pstar, c), pstar, c))


def check():
    assert S.Poly(pstar, c).is_irreducible
    line = {A: 0, r: 0, k: 0}
    chart = S.Matrix([p.subs(d, 1).subs(a, -A * k - h) for p in rows])
    assert all(
        S.expand(z) == 0
        for z in chart.subs(line)
        - S.Matrix([0, pstar / 64 + h * (c - 1) + h**2 / 4, 0, 0, 0])
    )
    assert red(S.diff(pstar, c) / 64) != 0
    origin = {**line, h: 0}
    J = chart.jacobian([A, r, k]).subs(origin).applyfunc(red)
    idx = [0, 2, 4]  # V, Y, B
    normal = J[idx, :]
    det = red(normal.det())
    assert S.expand(det + (19428 * c - 6545) / 384) == 0 and det != 0

    # Differentiate Lbar=1+zeta*x^3 at zeta=0. At this center K=0,
    # so variations of phi and psi disappear from every correction.
    zeta = S.Symbol("zeta")

    def shifted(vals):
        vals = [v.subs({A: 0, d: 1, r: 0}) for v in vals]
        return [
            v + (zeta * vals[i - 3] / 2 if i >= 3 else 0) for i, v in enumerate(vals)
        ]

    direction = S.Matrix(normalized(shifted(f), shifted(g), phi, psi, 0, 0, 0))
    direction = direction.subs({A: 0, d: 1, r: 0}).diff(zeta).subs(zeta, 0)
    direction = direction.applyfunc(red)
    assert direction[1] == 0
    derivative = (-normal.inv() * direction[idx, :]).applyfunc(red)
    b3 = derivative[2]
    D3 = red((J[3, :] * derivative)[0] + direction[3])
    assert S.expand(b3 + (132 * c - 215) / 3606) == 0 and b3 != 0
    assert S.expand(D3 + (1836 * c - 805) / 96160) == 0 and D3 != 0
    print("det(V,Y,B) in A,r,k:", det)
    print("b/t^3/T, D_*/t^3/T:", b3, D3)
    print("Both pstar centers excluded.")


if __name__ == "__main__":
    check()
