"""Exact checks for TRANSVERSE-TEN.md. Run python -B transverse_ten.py.

The unperturbed Puiseux counts are replayed directly at the pinned revision.
"""

import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

import sympy as s
from replay_constant import HERE, PIN

if not __debug__:
    raise RuntimeError("Use assertions.")


def readout():
    v, m, n, p, B, y, w, sigma = s.symbols("v m n p B y w s")
    b = (y - B) / 4
    W = 2 * (m * v - n) + p * v / (2 * b)
    g = w * (m * v + n - sigma * w) / 2
    i = b * w * (2 * sigma * w - m * v - n) / 2
    eta = m - n / v - 2 * sigma * w / v
    assert (
        s.cancel(
            (n * y / v + 2 * (y - 3 * b) * sigma * w / v + B * eta - y * m - p).subs(
                w, W / sigma
            )
        )
        == 0
    )
    j = (m * v + n) * ((y - B) * (m * v - n) + p * v) / 4
    assert s.cancel(sigma * (i + 2 * b * g).subs(w, W / sigma) - j) == 0
    d = p * v / (y - B)
    assert (
        s.cancel(
            sigma * g.subs(w, W / sigma) + (m * v - n + d) * (m * v - 3 * n + 2 * d)
        )
        == 0
    )
    assert (
        s.cancel(
            sigma * i.subs(w, W / sigma)
            - b * (m * v - n + d) * (3 * m * v - 5 * n + 4 * d)
        )
        == 0
    )
    assert s.cancel(s.diff(W, B) - 2 * p * v / (y - B) ** 2) == 0
    print("Elimination, pole cancellation and readout derivative OK.")


def small_b(lim):
    # Calligraphic F,G,H,I of the old t=1/a chart.
    V, X, L, tau = lim.V, lim.X, lim.Z, lim.t0
    y, B = lim.qv, lim.B
    prim = [lim.cf(lim.take(f, 0)) for f in (lim.F, lim.G, lim.H, lim.I)]
    J = s.Matrix(prim).jacobian([B, L]).subs({B: -2 * V * tau, L: s.Rational(1, 4)})
    assert J[0, 0] == s.S(1) / 32 and J[1, 0] == 0
    dF = s.cancel(J[2, 1] - J[2, 0] * J[0, 1] / J[0, 0])
    dI = s.cancel(J[3, 1] - J[3, 0] * J[0, 1] / J[0, 0])
    assert dF == -V * tau / 16 and dI == V * tau / 16
    a9 = s.Symbol("A9")
    dz = s.cancel(a9 / (8 * dF))
    assert s.cancel(dz * J[1, 1] + a9 / (16 * V * tau)) == 0
    assert s.cancel(a9 / 16 + dI * dz + a9 / 16) == 0
    for f, top in ((lim.K11, 11), (lim.K13, 13)):
        assert all(2 * m[0] + 3 * m[1] + 4 * m[2] + 5 * m[3] <= top for m in f.monoms())
    for f in (lim.F, lim.H):
        assert all(3 * (m[1] + m[3]) <= 2 * m[0] + 3 for m in f.monoms())
    # Away from the cusp use the fixed-slope heads and check their scale.
    for f, powers in zip(
        (lim.K11, lim.K12, lim.K13, lim.K15),
        ((4, 3, 0), (6, 3, 1), (5, 4, 1), (6, 5, 2, 0)),
    ):
        assert max(m[3] for m in f.monoms()) == len(powers) - 1
        for k, w in enumerate(powers):
            assert max(m[0] + 2 * m[2] for m in f.monoms() if m[3] == k) == w
    f, h = [lim.init(g, (1, 0, 2, 2), {19: 1, 20: 1, 3: 1}) for g in (lim.K11, lim.K13)]
    assert s.gcd(f.subs(X, 1), h.subs(X, 1)) == 1 and h.subs({X: 0, L: 1}) != 0
    assert lim.init(lim.K15, (1, 0, 2, 3), {19: 1, 3: 1}) == -s.S(1) / 16
    small_G = s.factor(lim.init(lim.K12, (1, 0, 2, 3), {19: 1, 3: 1}))
    assert small_G == 3 * X / 16
    assert s.expand(prim[0].subs(L, s.S(1) / 4) - (B + 2 * V * tau) / 32) == 0
    # Exceptional balanced finite-B solutions other than the cusp.
    F, H = [prim[j] for j in (0, 2)]
    root16 = 16 * L**2 - 56 * L + 21
    sol = s.solve([F, H], [B, V], dict=True)[0]
    assert (
        s.gcd(
            s.cancel(prim[3].subs(sol)).as_numer_denom()[0].subs({tau: 1, y: 1}), root16
        )
        == 1
    )
    assert (
        s.gcd(s.cancel(sol[B] - y).as_numer_denom()[0].subs({tau: 1, y: 1}), root16)
        == 1
    )
    print("All finite-B weights, regular slope, both noncusp roots and cusp pivot OK.")


def cusp():
    w, tau, p, sigma = s.symbols("w tau p sigma")
    M = p**2 / (2 * sigma * tau**2)
    P, Q = -2 * tau * w * M, (2 + 1) * tau * w * M
    assert s.cancel(Q + P / 2 - p**2 * w / (sigma * tau)) == 0
    a, B, c, v = s.symbols("a B c v")
    # Scaled variables Y,z,t,w. Last two rows divided by t^4.
    t = 1 / a
    tr = s.Matrix([t * B, t * t * c, t, t * t * v]).jacobian([a, B, c, v])
    assert s.cancel(tr.det() + t**7) == 0
    assert 5 + 6 + (6 - 4) + (7 - 4) == 16
    print("Pure transverse slope, residual and determinant sign OK.")


def replay():
    with TemporaryDirectory(prefix="mf25-transverse-") as wd:
        base = Path(wd)
        for file in ("a_ten_lines.py", "a_ten_limits.py", "a_ten_special.py"):
            data = subprocess.check_output(
                [
                    "git",
                    "cat-file",
                    "blob",
                    f"{PIN}:MultiplicationBudget/degree32/synthesis/{file}",
                ],
                cwd=HERE,
            )
            (base / file).write_bytes(data)
        sys.path.insert(0, wd)
        import a_ten_limits as lim
        import a_ten_special as spc

        assert Path(lim.__file__).parent == Path(spc.__file__).parent == base
        lim.fixed()
        lim.axes()
        lim.small()
        lim.caxis()
        lim.ordinary()
        spc.check()
        small_b(lim)


if __name__ == "__main__":
    readout()
    cusp()
    replay()
