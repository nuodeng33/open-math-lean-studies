"""B-ELEVEN, finite multiplier charts over Q. Uses B-SEVEN-15/check.py.
Python 3.12, SymPy 1.14, python-flint 0.9.0. Keep assertions enabled."""

import sys
from pathlib import Path

import sympy as S
from flint import fmpq
from flint import fmpq_poly as Poly

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "B-SEVEN-15"))
from check import A, F, G, P, Q, R, c, d, f, g, pstar, r, red, rows, series

if not __debug__:
    raise RuntimeError("Enable assertions")

a, k = S.symbols("a k")
theta = series(-3 * S.S.Half)[3]
b = a + A * k
eq = S.Matrix(
    [
        S.expand(x)
        for x in [
            R + a * A + k * d,
            P + a * d + k * r,
            Q + a * r + k * c,
            2 * G + k * (4 * a + 3 * A * k) / 8,
            4 * F - 2 * (a - A * k) * R - 2 * k * P + k**2 * theta,
        ]
    ]
)
x, y, z, t = S.symbols("x y z t")


def pc(x):
    return Poly([fmpq(str(q)) for q in S.Poly(x, d).all_coeffs()[::-1]])


def main_chart():
    a0 = (-R - k * d).subs(A, 1)
    pol = [q.subs({A: 1, a: a0}).expand() for q in eq]
    assert not pol[0]
    basis = S.groebner(pol[1:], k, r, c, d, domain=S.QQ, order="grevlex")
    assert basis.is_zero_dimensional
    print("Ordinary basis ready, converting to lex.", flush=True)
    gb = list(basis.fglm(order="lex"))
    assert len(gb) == 4 and gb[-1].free_symbols == {d}
    mod = pc(gb[-1])
    assert mod.degree() == 94

    def powers(var, v):
        s = S.expand(var - v)
        assert not (s.free_symbols - {d})
        e = pc(s)
        table = [Poly([1])]
        for _ in range(8):
            table.append(table[-1] * e % mod)
        return table

    kt, rt, ct = [powers(w, p) for w, p in zip([k, r, c], gb[:3])]

    def ev(h):
        return (
            sum(
                (
                    kt[i] * rt[j] * ct[l] * pc(val)
                    for (i, j, l), val in S.Poly(h, k, r, c).terms()
                ),
                Poly(),
            )
            % mod
        )

    assert all(not ev(q) for q in pol)
    assert all(mod.gcd(w).degree() == 0 for w in (mod.derivative(), ev(a0 + k), kt[1]))
    print("94 reduced ordinary directions; k and b units.")


def line():
    assert list(
        S.groebner(
            [h.subs({A: 0, d: 1}) for h in eq], a, k, r, c, domain=S.QQ, order="lex"
        )
    ) == [a + pstar / 64, k, r]
    cut = {A: 0, d: 1, r: 0, k: 0, a: -pstar / 64}
    J = eq.jacobian([A, r, k]).subs(cut)
    det = S.factor(J[[2, 3, 4], :].det())
    assert (
        S.expand(
            det * 131072
            + 258048 * c**7
            - 1026048 * c**6
            + 1670400 * c**5
            - 1452032 * c**4
            + 724112 * c**3
            - 202440 * c**2
            + 27867 * c
            - 1225
        )
        == 0
    )
    assert all(
        S.gcd(det, h) == 1
        for h in [pstar, S.diff(det, c), J[[0, 2, 3], :].det(), J[[2, 3], :2].det()]
    )
    print("Seven transverse line directions, all with nonzero k slope.")
    J = J.subs(a, 0)
    # At pstar=0. Differentiate the L13 term and the linear b*t input.
    df = [S.S.Zero] * 3 + [e / 2 for e in f[:-3]]
    dg = [S.S.Zero] * 3 + [e / 2 for e in g[:-3]]
    dp, dq, df0, dr, dg0 = rows(df, dg)
    column = S.Matrix([dr, dp, dq, 2 * dg0, 4 * df0]).subs(cut)
    i = [0, 2, 4]
    # At a=k=0 the terms containing multiplier variations already occur in J.
    assert red(J[i, :].det()) != 0
    pair = []
    for rhs in (S.Matrix([1, 0, 0, 0, 0]), -column):
        v = J[i, :].inv() * rhs[i, 0]
        pair.append((red(v[2]), red((J[3, :] * v)[0] - rhs[3])))
    (k1, g1), (k2, g2) = pair
    assert all(red(h) != 0 for h in [k2, g1, g2, k1 * g2 - k2 * g1])
    print("pstar responses", pair)


def rchart():
    assert list(
        S.groebner([q.subs({A: 0, d: 0, r: 1}) for q in eq], c, a, k, domain=S.QQ)
    ) == [c, a - S.Rational(5, 8), k]
    assert list(
        S.groebner([q.subs({A: 0, d: 0, r: 0, c: 1}) for q in eq], a, k, domain=S.QQ)
    ) == [1]
    spec = {A: 0, d: 0, r: 1, c: 0, k: 0, a: S.Rational(5, 8)}
    variables = [A, d, c, a, k]
    j = eq.jacobian(variables).subs(spec)
    assert j.det() == S.Rational(125, 4096)
    u = S.symbols("u")
    f1 = [f[i] + (u * t * t * f[i - 2] / 2 if i >= 2 else 0) for i in range(14)]
    g1 = [g[i] + (u * t * t * g[i - 2] / 2 if i >= 2 else 0) for i in range(14)]
    P1, Q1, _, R1, G1 = rows(f1, g1)
    F1 = -2 * (
        g1[13]
        + (g1[1] - 2 * A) * g1[12]
        + (g1[2] - 2 * A * g1[1] + 3 * A**2 - 2 * d) * G1
    )
    row = [
        R1 + a * A + k * d - x * b * t,
        P1 + a * d + k * r - y * b * t * t,
        Q1 + a * r + k * c - z * b * t**3,
        2 * G1 + k * (4 * a + 3 * A * k) / 8,
        4 * F1
        - 2 * (a - A * k) * R1
        - 2 * k * P1
        + k * k * (theta - 3 * u * t * t * A / 4),
    ]
    v = j.inv() * S.Matrix([x * S.Rational(5, 8), 0, 0, 0, 0])
    assert list(v) == [x, 0, 5 * x / 4, 0, 0]
    line = {**spec, **{w: spec[w] + t * val for w, val in zip(variables, v)}}
    v2 = -j.inv() * S.Matrix([q.subs(line).expand().coeff(t, 2) for q in row])
    assert S.expand(v2[4] + (5 * x * x + 40 * y - 8 * u) / 16) == 0
    print("r=1: unique simple direction, k2=-(5*x^2+40*y-8*L14)/16.")


if __name__ == "__main__":
    line()
    rchart()
    main_chart()
