"""Exact escape loci and Taylor obstructions for the B nine-slot theorem.
Run with assertions. The B-SEVEN-15/check.py identities are separate inputs.
"""

import sys
from itertools import combinations
from pathlib import Path

import sympy as S
from flint import fmpq, fmpq_poly

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "B-SEVEN-15"))
from check import A, F, G, P, Q, R, c, d, pstar, r

if not __debug__:
    raise RuntimeError("Run with assertions")

b = S.symbols("b")
H, Z, Y, D, B = eq = [
    S.expand(z) for z in [R + b * A, P + b * d, Q + b * r, G, 2 * F - b * R]
]
half = S.Rational(1, 2)


def pc(x):
    return fmpq_poly([fmpq(str(t)) for t in S.Poly(x, d).all_coeffs()[::-1]])


def main_chart():
    sh = [z.subs(A, 1) for z in eq]
    basis = S.groebner(sh[1:], r, b, c, d, domain=S.QQ, order="grevlex")
    assert basis.is_zero_dimensional
    gb = list(basis.fglm(order="lex"))
    assert len(gb) == 4
    mod = pc(gb[-1])
    assert mod.degree() == 63
    assert not (gb[-1].free_symbols - {d})

    def powers(var, y):
        el = S.expand(var - y)
        assert el.free_symbols <= {d}
        x = pc(el)
        table = [fmpq_poly([1])]
        for _ in range(6):
            table.append(table[-1] * x % mod)
        return table

    rr, kk, cc = [powers(x, y) for x, y in zip([r, b, c], gb[:3])]

    def ev(x):
        return (
            sum(
                (
                    rr[i] * kk[j] * cc[k] * pc(z)
                    for (i, j, k), z in S.Poly(x, r, b, c).terms()
                ),
                fmpq_poly(),
            )
            % mod
        )

    assert all(not ev(f) for f in sh[1:])
    assert all(mod.gcd(t).degree() == 0 for t in (mod.derivative(), ev(sh[0]), kk[1]))
    print("A=1: 63 reduced points over Qbar; both b,H are units.")


def other_charts():
    # d=1
    sub = {A: 0, d: 1}
    repl = -P.subs(sub)
    assert S.expand(repl.subs(r, 0) + pstar / 64) == 0
    yz = [S.cancel(t.subs(sub).subs(b, repl) / r) for t in (Y, D, B)]
    assert list(S.groebner(yz, c, r, domain=S.QQ)) == [1]
    j = S.Matrix([Y, D, B]).jacobian([A, r]).subs(sub).subs(r, 0).subs(b, -pstar / 64)
    minors = [S.factor(j[list(ii), :].det()) for ii in combinations(range(3), 2)]
    assert S.gcd_list(minors) == 1
    print("d=1: only r=0, with normal rank two along the line.")

    # r=1
    cut = {A: 0, d: 0, r: 1}
    assert list(S.groebner([x.subs(cut) for x in eq[1:]], c, b, domain=S.QQ)) == [
        c,
        b - S.Rational(5, 8),
    ]
    spec = {**cut, c: 0, b: S.Rational(5, 8)}
    J = S.Matrix(eq).jacobian([A, d, c, b]).subs(spec)
    assert J[3, :] == J[1, :] / 8
    direction = J.extract([0, 1, 2, 4], range(4)).inv() * S.Matrix([1, 0, 0, 0])
    assert list(direction) == [S.Rational(8, 5), 0, 2, 0]
    t = S.symbols("t")
    line = {**spec, A: direction[0] * t, c: direction[2] * t}
    assert S.expand((D - Z / 8).subs(line)).coeff(t, 2) == S.Rational(1, 40)
    print("r=1: b=5/8 and obstruction H^2/40.")

    # b infinite. Keep only the required low weights after c=1.
    assert S.gcd(R.subs({A: 1, d: 0, r: 0}), G.subs({A: 1, d: 0, r: 0})) == 1

    def low(x):
        y = S.expand(x.subs({A: A * t, d: d * t**2, r: r * t**3, c: 1}))
        return S.expand(sum(y.coeff(t, i) for i in range(4)))

    assert S.expand(low(R) - (35 * A**3 - 60 * A * d + 24 * r) / 16) == 0
    assert low(R) == 8 * low(G)
    assert low(F) == A / 2 and low(P) == S.Rational(3, 4) and low(Q) == -9 * A / 8
    print("c=1: limiting weighted forms for b infinite checked.")


if __name__ == "__main__":
    other_charts()
    main_chart()
