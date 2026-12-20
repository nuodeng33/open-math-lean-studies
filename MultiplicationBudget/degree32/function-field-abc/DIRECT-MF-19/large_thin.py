"""Exact checks for LARGE-THIN.md. Pass the pinned degree32/synthesis path."""
from itertools import combinations
from pathlib import Path
import sys

import sympy as sp
from flint import fmpq

from constant_fibre import (A, D, G, K, L, Lam, P, T, a, b, g, k, names,
                            s3, substitute, u, w, y)

sys.path.insert(0, str(Path(sys.argv[1]).resolve()))
import a_quadratic_quartic as qq
from a_quadratic_line import ke
from a_uniform_axis import J, U, V, W, delta, eps, o, q, sub, v, zz

assert __debug__
S = v[20]
p = v[21] - 4
B = v[4]
X = eps  # Reused slot in the Laurent ring for the finite-L calculation.


def large_shift_bounds():
    # CONSTANT-ESCAPE section 2 with g replaced by g-K/4.
    for h, n, expected in ((0, 1, [0, 2, 2, 2, 3]), (1, 2, [2, 4, 4, 4, 6]),
                           (2, 3, [4, 6, 6, 7, 11])):
        out = []
        for f in (s3, A, D, P, G + 4*L*u*D):
            f = substitute(f.subs({"a": 1}), g=g-K*fmpq(1, 4))
            out.append(max(h*(m[2]+2*m[10]) + n*(m[3]+m[5]) + (2*h-n)*m[4]
                           for m in f.monoms()))
        assert out == expected

    # Rows 0, 3, 5, 6 after removing W, with r of higher order.
    # The first three indices refer to the small quantities beta, j and eps*y.
    gamma, Q, H, Y, W0 = sp.symbols("g Q H Y W")
    def evaluate(f):
        return sum(sp.Rational(str(t))*gamma**m[4]*(2/(gamma-1))**m[1]
                   * Y**m[20]*Q**m[38]*H**m[40]*W0**m[2]
                   for m, t in qq.head(f).to_dict().items() if m[34] == 0)
    W0 = sp.solve(evaluate(qq.rows[2]), W0)[0]
    M = sp.Matrix([sp.cancel(evaluate(qq.rows[i])*(gamma-1)**4)
                   for i in (0, 3, 5, 6)]).jacobian([Q, H, Y])
    d = sp.gcd_list([M[list(i), :].det() for i in combinations(range(4), 3)])
    assert sp.Poly(d, gamma).monic().as_expr() == sp.expand(gamma**3*(gamma-1)**6)
    assert qq.head(qq.F5, True).subs({1: 0, 2: 0}).derivative(4).derivative(4).derivative(20) == 24
    print("Large L: extended weights, leading rank and pole checked.")


def large_shift():
    # Use G as the old variable and r as the old B15 scaled by eps.
    r0 = J + p*q/4
    base = {0: zz, 1: p/2, 2: q/2, 4: zz, 34: r0, 35: zz}
    src = qq.rows
    assert all(not sub(src[i], base) for i in (0, 1, 2, 3, 5, 6))
    def deriv(f, i):
        return sub(f.derivative(i), base)
    assert [[deriv(src[i], j) for j in (1, 2, 34)] for i in (0, 1, 2)] == [
        [q, p, o], [-2*o, zz, zz], [zz, -2*o, zz]]
    def total(f, i):
        u1, w1 = deriv(src[1], i)/2, deriv(src[2], i)/2
        r1 = -deriv(src[0], i) - u1*q - w1*p
        return deriv(f, i)+deriv(f, 1)*u1+deriv(f, 2)*w1+deriv(f, 34)*r1
    assert [total(src[6], j) for j in (0, 4, 35)] == [zz, zz, p*r0]

    # eps in the input is replaced by 1-X. All Laurent expressions in X
    # are regular at eps=0. Before replacing T and delta by eps times
    # their rescaled variables they have weight 4.
    wt = {**qq.phys, 38: 5, 4: 4, 35: 4}
    init = {1: -o-X, 2: zz, 34: zz}
    vals, res, _ = qq.solve([sub(f, {0: o-X}) for f in src], wt, 8, init)
    change = B - X*(1-X)*(4*v[19]-v[21]**2)/8
    def shift(f):
        return qq.normal(sub(f, {4: change}))
    assert not any(vals[2][:5])
    e6 = [shift(f) for f in res[6]]
    assert not any(e6[:7]) and not e6[8]
    assert qq.at(e6[7], 0) == 0 and qq.at(e6[7], 1) == -2*B*S
    assert not e6[7].subs({4: 0, 35: 0})
    print("Large L: exact first differential (0,0,p*r0) and all weights through 8.")


def regular():
    # Solve E0,E1,E2 and the corrected Z equation, using the coefficient
    # of R15 as an auxiliary variable. Its prescribed value is restored last.
    Z = v[5]
    correction = ((1+2*X)*(U+1+2*X)+4*B-Z-X*(2*X+1)*v[21]/2
                  +(X-o/2)*(v[19]-v[21]**2/4)+(X+o/2)*v[33]*q)
    src = [sub(f, {3: o+X}) for f in ke]
    init = {1: -o-2*X, 2: zz, 34: zz, 4: zz}
    wt = {**qq.phys, 38: 3, 5: 6, 35: 6}
    # The pinned solver checks the leading determinant -4 X^3.
    vals, out, _ = qq.solve([*src[:3], correction, *src[3:]], wt, 12, init, pole=3)
    assert vals[2][3] == -X*q
    assert not any(vals[1][:3]) and vals[1][3].subs({38: 0}) == S/4
    assert all(not any(vv[:9]) for vv in out[4:])
    assert not any(out[8][:12])
    aa, bb, cc, dd = [vv[9].subs({38: 0}) for vv in out[4:8]]
    comb = qq.normal(cc+2*dd)
    A9 = (-v[14]+v[16]*v[21]/2+v[17]*S/2-3*v[19]*S*v[21]/8+v[19]*J/2
          -S**3/8+S*v[21]**3/32-3*v[21]**2*J/8)
    assert comb.derivative(5) == 2*X**4*S
    assert qq.normal(aa-X**2*A9+S*delta/4) == 0
    assert qq.normal(cc+comb-(8*X**2+2*X-1)*S*delta/2) == 0
    assert qq.normal(bb-comb/2-(2*X**2-2*X+1)*S*delta/8) == 0
    # Direct complementary row. No division by the vanishing u at X=-1/2.
    assert qq.normal(out[8][12].subs({38: 0})-S*comb/4
                     +(3+4*X)*(4*X-1)*S**2*delta/16) == 0
    print("Finite L: weight 9, complementary row to weight 12, and linear pivots.")


def signs():
    # Check the leading k and k+2*Lambda in the division coordinates.
    freeze = {**{i: 0 for i in names[10:] if i != 'y'},
              "a": 1, "L": fmpq(5, 4), "u": fmpq(3, 2)}
    def coeff(f):
        return substitute(f.subs(freeze), b=y*fmpq(1, 4),
                          w=-y*fmpq(1, 4)).derivative(12).subs({"y": 0})
    assert [coeff(f) for f in (Lam, k, T)] == [fmpq(1, 2), fmpq(-1, 2), 0]
    assert sum((13, 14, 15, 17, 25, 27))-2*3-3*9 == 78
    # Row transform E3,E5,E6 -> E5+2E6,E3,E5.
    assert sp.Matrix([[0, 1, 2], [1, 0, 0], [0, 1, 0]]).det() == 2
    def perm(order):
        return sp.eye(len(order))[[i-1 for i in order], :].det()
    assert perm([4, 5, 2, 6, 7, 1, 3]) == perm([1, 2, 3, 7, 4, 5, 6]) == -1
    x = sp.Rational(1, 4)
    assert x**2*(2*x**2-2*x+1)/2 == sp.Rational(5, 256)
    assert -2*sp.Rational(5, 256)*4**5 == -40
    print("Signed changes, k and constant asymptotic checked.")


if __name__ == "__main__":
    large_shift_bounds()
    large_shift()
    regular()
    signs()
