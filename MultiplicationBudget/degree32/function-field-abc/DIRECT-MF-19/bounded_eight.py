"""Exact support, scales and low equations for BOUNDED-EIGHT.md.

Uses SymPy and the pinned a-nine-height certificate. Run with -B.
"""

import json
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

import sympy as sp
from replay_constant import HERE, PIN

q, a, b, x, y, z, j, Q, n3, n5, n6 = sp.symbols("q a b x y z j Q n3 n5 n6")
H, V, P, Z, S12, S10, S9, S7 = sp.symbols("H V P Z S12 S10 S9 S7")
t, r, f, Z1 = sp.symbols("t r f Z1")
d0 = x - a
f0 = y - b
g0 = z - a * f0 - b * d0
A = x - 2 * a
B = y - 2 * b
C = z - 2 * a * y - 2 * b * x + 6 * a * b
mu = S12 - a * d0
h6 = S10 - b * f0 - d0 * mu
h5 = S9 - a * g0 - f0 * mu
h3 = S7 - g0 * mu - a * h5 - b * h6
u = n6 - q * h6 - j * A
w = n5 - q * h5 - j * B
ell = n3 - q * h3 - j * C
D = ell - (y - 3 * b) * u - (x - 3 * a) * w
vec = (B * ell - C * w, C * u - A * ell, A * w - B * u)
det = sum(c * v for c, v in zip((H, V, P), vec))
c65 = w * (H - A * Z) - u * (V - B * Z)
c63 = ell * (H - A * Z) - u * (P - C * Z)
c53 = ell * (V - B * Z) - w * (P - C * Z)
a6 = 2 * w * A + D
a5 = 2 * u * B + D
a3 = 2 * u * w * C + D * ell
guard1 = a3 - a6 * b * u - a5 * a * w + 4 * u * w * a * b
guard2 = (
    a3 - a6 * f0 * u - a5 * d0 * w + a6 * a5 + (2 * w * d0 - a6) * (2 * u * f0 - a5)
)
numer = Z * D - 2 * w * (H - A * Z)


def heads(expr):
    """Maximal exponent pairs in the product order, not just a face."""
    coeff = {}
    for term in sp.Add.make_args(sp.expand(expr.subs(q, Q / a / b))):
        pw = term.as_powers_dict()
        i, k = pw[a], pw[b]
        coeff[i, k] = coeff.get((i, k), 0) + term / a**i / b**k
    return {
        k: sp.factor(v)
        for k, v in coeff.items()
        if not any(i >= k[0] and h >= k[1] and (i, h) != k for i, h in coeff)
    }


def support():
    assert heads(u) == {(1, 0): 2 * j, (-1, 1): -Q, (2, -1): -Q}
    assert heads(w) == {(1, 0): Q, (0, 1): 2 * j}
    assert heads(ell) == {(2, 0): 2 * Q, (-1, 2): Q, (1, 1): -6 * j}
    assert heads(vec[0]) == {(2, 1): -10 * Q, (-1, 3): -2 * Q}
    assert heads(vec[1]) == {(0, 2): -4 * Q, (3, 0): -2 * Q, (1, 1): 6 * n6}
    assert heads(vec[2]) == {(2, 0): -4 * Q, (0, 1): 2 * n6, (-1, 2): -2 * Q}
    assert not sp.expand(w * det + vec[2] * c53 - vec[0] * c65)
    assert not sp.expand(2 * w * (H - A * Z) - 2 * u * (V - B * Z) - 2 * c65)
    print("All maximal powers of the half-difference and three minors checked.")


def leading(expr, change, power):
    """Constant term after multiplying by t**power. Also verify regularity."""
    a0 = sp.cancel(expr.subs(change, simultaneous=True) * t**power)
    num, den = a0.as_numer_denom()
    assert den.subs(t, 0) != 0
    return sp.cancel(num.subs(t, 0) / den.subs(t, 0))


def check_rows(change, exprs, powers, wanted):
    assert len(exprs) == len(powers) == len(wanted)
    vals = [leading(e, change, k) for e, k in zip(exprs, powers)]
    for v0, v1 in zip(vals, wanted):
        assert not sp.cancel(v0 - v1), (v0, v1)
    return vals


def degree_nine():
    change = {b: y - f / t, q: t}
    v0 = check_rows(
        change,
        (u, w, ell, D, c63, c53, guard1, guard2),
        (1, 1, 2, 2, 2, 3, 4, 4),
        (
            -(f**2),
            -2 * f * j,
            -(f**3),
            2 * f**3,
            ((4 * a - x) * Z - H) * f**3,
            2 * Z * f**4,
            -4 * f**6,
            -4 * f**6,
        ),
    )
    change[Z] = t * Z1
    assert sp.expand(leading(c53, change, 2) - f**3 * (2 * f * Z1 - V)) == 0
    assert sp.cancel(leading(numer, change, 1).subs(H, 0) / v0[3] - Z1) == 0
    coords = sp.Matrix([(j / f) ** 2 + x - 4 * a, j / f, f**-2])
    assert sp.cancel(coords.jacobian([a, f, j]).det()) == -8 / f**4
    print("Degree nine: low equations, guards, shape Jacobian and q*s limit.")


def degree_eight():
    exprs = (u, w, ell, D, det, c65, guard1, guard2, numer)
    first = {a: 1 / t, b: r / t, q: Q * t**2 / r, Z: t * Z1}
    vals = check_rows(
        first,
        exprs,
        (1, 1, 2, 2, 3, 1, 4, 4, 1),
        (
            2 * j - Q / r,
            Q + 2 * j * r,
            2 * (Q - 3 * j * r),
            2 * (Q + 3 * j * r),
            -2 * Q * (5 * H * r + V),
            H * (Q + 2 * j * r) + V * (Q / r - 2 * j) + 4 * Q * Z1,
            4 * (-5 * Q**2 - 2 * Q * j * r + 9 * j**2 * r**2),
            4 * (-3 * Q**2 + 2 * Q * j * r + 3 * j**2 * r**2),
            -2 * (H * Q + 2 * H * j * r + Q * Z1 + Z1 * j * r),
        ),
    )
    data = {V: -5 * H * r, Z1: H * (Q - 3 * j * r) / Q}
    assert not sp.cancel(vals[5].subs(data))
    assert not sp.cancel(
        (vals[8] / vals[3]).subs(data)
        - H * (-2 * Q**2 + 3 * j**2 * r**2) / (Q * (Q + 3 * j * r))
    )
    assert vals[4].diff(r) == -10 * H * Q and vals[5].diff(Z1) == 4 * Q
    assert leading(vec[2], first, 2) == -4 * Q

    second = {a: -1 / t**2, b: r / t**3, q: -Q * t**5 / r, Z: t * Z1}
    vals = check_rows(
        second,
        exprs,
        (2, 3, 5, 5, 7, 3, 10, 10, 4),
        (
            -2 * j,
            2 * j * r,
            6 * j * r,
            -6 * j * r,
            2 * H * Q * r * (r**2 - 5),
            2 * (H * j * r - Q * Z1 * (r**2 - 2)),
            36 * j**2 * r**2,
            12 * j**2 * r**2,
            2 * Z1 * j * r,
        ),
    )
    r0 = sp.sqrt(5)
    assert not sp.cancel(vals[5].subs(Z1, H * j * r / (3 * Q)).subs(r, r0))
    assert not sp.cancel(
        (vals[8] / vals[3]).subs(Z1, H * j * r / (3 * Q)) + H * j * r / (9 * Q)
    )
    assert vals[4].diff(r).subs(r, r0) == 20 * H * Q
    assert vals[5].diff(Z1).subs(r, r0) == -6 * Q
    assert leading(vec[2], second, 4).subs(r, r0) == 6 * Q
    print("Degree eight: both scales, residual, pivots and original guards.")


def certificate():
    with TemporaryDirectory(prefix="mf25-nine-") as path:
        root = Path(path)
        for name in ("a_nine_height.py", "a-nine-height.json"):
            (root / name).write_bytes(
                subprocess.check_output(
                    [
                        "git",
                        "cat-file",
                        "blob",
                        f"{PIN}:MultiplicationBudget/degree32/synthesis/{name}",
                    ],
                    cwd=HERE,
                )
            )
        sys.path.insert(0, path)
        import a_nine_height as nine

        assert Path(nine.__file__).parent == root
        nine.check()
        data = json.loads((root / "a-nine-height.json").read_text())
        assert len(data["mod"]) == 131
        # At degree eight the constant of h9 is -A9/2, and R7 changes
        # just its linear coefficient by -1/2.
        T, R, v = sp.symbols("T R v")
        syms = sp.symbols("s2:10")
        S = 1 + sum(k * T**i for i, k in enumerate(syms, 2))
        Y = sp.expand(S - v * (T + R * T**9))
        h = [sp.Integer(1)]
        for i in range(1, 10):
            h.append(
                sp.expand(
                    (Y.coeff(T, i) - sum(h[j] * h[i - j] for j in range(1, i))) / 2
                )
            )
        assert h[9].diff(R) == -v / 2
        assert h[9].coeff(v, 9) == -sp.binomial(sp.Rational(1, 2), 9)
        assert sp.gcd(h[9].subs(R, 0), v) == 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Keep assertions enabled.")
    support()
    degree_nine()
    degree_eight()
    certificate()
