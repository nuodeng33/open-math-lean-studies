"""Check the direction conventions and signed factors of BOUNDED-COUNT.md."""

import sympy as sp
from division import (
    B,
    S,
    V,
    W,
    a,
    b,
    cv,
    e,
    eta0,
    h,
    out,
    substitute,
    x,
    y,
    z,
)


def division_coordinates():
    M0 = S[12] - a * (x - a)
    G = z - a * (y - b) - b * (x - a)
    H6 = S[10] - b * (y - b) - (x - a) * M0
    H5 = S[9] - a * G - (y - b) * M0
    H3 = S[7] - G * M0 - a * H5 - b * H6
    pv = {i: cv(e, W, i) + V.get(i, 0) for i in range(13)}
    for i, hi in zip((6, 5, 3), (H6, H5, H3)):
        assert pv[i] - hi - pv[8] * W[i] == -(h + B[15] if i == 3 else V[i])
    cols = [2, 3, 4, 5, 6, 7, 8]
    for j, i in enumerate((8, 6, 5, 4, 2, 1, 0)):
        g = substitute(pv[i], eta=eta0)
        assert g.derivative(cols[j]) == (-1 if j < 4 else 1)
        assert not any(g.derivative(c) for c in cols[j + 1 :])
    for i, j in enumerate((6, 5, 4)):
        f = substitute(out[j], eta=eta0)
        assert f.derivative(i + 6) == 2
        assert not any(f.derivative(c) for c in cols[5 + i :])
    assert (-1) ** (1 + 7 + 3 * 6 + 4) == 1
    print("Three old displacements, seven coordinate pivots and three output pivots OK")


def signs():
    h, t, j, r, f, Q, w, u, ell, c3, c6 = sp.symbols("H t j r f Q w u ell c3 c6")
    c53 = sp.Matrix([[-ell / u, w / u]])
    c65 = sp.Matrix([[1, 0]])
    c63 = sp.Matrix([[0, 1]])
    assert sp.Matrix.vstack(c63, c53).det() == ell / u
    dr = (c6 * c65 - c3 * c53) / w
    assert sp.Matrix.vstack(dr, c65).det() == c3 / u
    # Degree nine. Each factor listed in the order of the proof.
    b0 = sp.Matrix([(j / f) ** 2 + sp.Symbol("x") - 4 * sp.Symbol("a"), j / f, f**-2])
    sj = b0.jacobian([sp.Symbol("a"), f, j]).det()
    assert sj == -8 / f**4
    low = sp.Matrix([[sp.Symbol("p"), -(f**3)], [2 * f**4, 0]]).det()
    k = (-1) * low * (-1) * (-1) ** (7 * 3) * (2 * f) ** 7 * (-2 * f**2) ** 3 * sj
    assert sp.factor(k) == -(2**14) * f**16
    # Degree eight. Put q and Z-t*Z1 into the augmented Jacobian.
    I = sp.Matrix([Q * t**2 / r, 1 / t, r / t])
    II = sp.Matrix([-Q * t**5 / r, -1 / t**2, r / t**3])
    assert I.jacobian([t, r, Q]).det() == -1 / (t * r)
    assert II.jacobian([t, r, Q]).det() == -2 / (t * r)
    assert (-1) ** (9 + 11) == 1
    hprime = sp.Symbol("hprime")
    piv = (-1) ** (9 + 1 + 7) * 4 * j * (2 * j) ** 7 * 4 * hprime / j
    for p1, p2 in ((-10 * Q * h, 4 * Q), (20 * Q * h, -6 * Q)):
        assert sp.cancel(piv * p1 * p2 / (hprime * j**7 * Q**2 * h)).is_positive
    print("Two row changes, degree-nine sign, and both degree-eight orientations OK")


def cuts():
    tau, v, G, H = sp.symbols("tau v G H")
    # v=j^{-2}, G and H here stand for the two consecutive root coefficients.
    R6 = -2 * G / v
    R5 = -2 * (H - tau * v * G / 2) / v
    r = -R5 / (5 * R6)
    D9 = 3 * (4 * H - 2 * tau * v * G) ** 2 - 50 * (tau * v * G) ** 2
    assert sp.cancel(3 * r**2 / v - 2 * tau**2 * v / 16 - D9 / (400 * v * G**2)) == 0
    print("The direction switch is the old ninth-degree cut exactly.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use assertions.")
    division_coordinates()
    signs()
    cuts()
