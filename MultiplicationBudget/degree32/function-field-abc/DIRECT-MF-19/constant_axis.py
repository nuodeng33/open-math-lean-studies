"""Exact leading systems for CONSTANT-AXIS.md. Run python -B constant_axis.py."""

import sympy as sp
from flint import fmpq

from constant_fibre import (
    A, D, G, H4, J, Jw, K, L, Lam, P, Z, a, b, g, k, names, one,
    ring, s3, substitute, top, u, w, x, y, z,
)
from division import var

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

# S0 occurs only in Z, where we set the target constant to zero first.
dev = var["s0"]
j = z - 3*x*y*H4


def small_axes():
    def balanced(row):
        return substitute(top(row, 5), L=0*one, a=x*H4, b=y*H4, g=-H4)

    for row, m in [(J, u), (Jw, w)]:
        assert balanced(row) == -m*(7*u*w*fmpq(1, 2) + j*fmpq(1, 16))

    for first in (True, False):
        large, small = (u, w) if first else (w, u)
        alpha = -y*H4 if first else one
        orient = 1 if first else -1
        flag = {"b": (y-dev)*H4} if first else {"a": (x-dev)*H4}

        def face(row, d, e):
            # Scale with N^d (m/N)^e. Terms on the far boundary carry
            # the additional bounded parameter m^3/N^4.
            assert not row.derivative(25)
            pieces = [{}, {}]
            for mm, q in substitute(row, **flag).to_dict().items():
                i = int(sum(mm[2:5])+2*mm[5]+2*mm[10])
                h = int(orient*(mm[3]-mm[4])-mm[25])
                assert i <= d and 3*(i-d)+h-e <= 0
                if 3*(i-d)+h-e == 0:
                    assert d-i in (0, 1)
                    pieces[d-i][mm] = q
            return [substitute(ring.from_dict(f), g=-K*H4) for f in pieces]

        C, M = large*dev, large*small
        F = L**2+K*H4
        assert face(D if first else A, 3, -1) == [
            dev*L*(L**2+3*K*H4), alpha*large**2
        ]
        assert face(P, 3, 0) == [3*F*C+8*L*M+j*L*K*fmpq(1, 2), 0]
        assert face(orient*G, 5, 0) == [
            K*(3*L**2*H4+K*fmpq(1, 8))*C, -4*alpha*large**3*L
        ]
        lead, _ = face(J if first else Jw, 5, 1)
        assert substitute(lead, L=0*one, K=one, s0=0*one) == -large*(
            7*M*fmpq(1, 2)+j*fmpq(1, 16)
        )
    print("Both vanishing-flag directions excluded by leading systems.")


symbols = sp.symbols(" ".join(names))
a0, _, l, U, W, gamma = symbols[:6]
kap, zz, yy, xx, s12, s10, s9, s7 = symbols[10:18]
h = symbols[25]
r = zz/yy
delta = 16*xx**2 - 24*xx*r + 6*r**2 - 16*s12 + 24*s9/yy


def limit(row, d, weights):
    assert not any(row.degrees()[6:10])
    # B_i = R_i/K. All B slots are lower order at the indicated bounds.
    po = substitute(row.subs({"s0": 0}), b=(y+dev)*fmpq(1, 3))
    terms = {}
    for mm, q in po.to_dict().items():
        i = sum(ex*mm[idx] for ex, idx in zip(weights, (2, 3, 4, 5, 10, 25)))
        assert i <= d
        if i == d and not any(mm[26:]):
            terms[mm] = q
    return sp.sympify(str(ring.from_dict(terms)).replace("^", "**"),
                      locals=dict(zip(names, symbols)))


def solve_linear(poly, variable, pivot):
    assert sp.cancel(poly.diff(variable)-pivot) == 0
    return sp.cancel(-poly.subs(variable, 0)/pivot)


def degenerate():
    for row, n, target in [
        (A, 2, a-x), (P, 2, 4*a*b-2*a*y-4*b*x-z+2*y*x),
        (D, 2, 3*b-y),
    ]:
        assert row.derivative(3).derivative(3) == 2*target
    # Intermediate scale h=3b-y with weights from |u|^(1/2).
    weights = (1, 2, 0, 2, 2, -1)
    A0, P0, D0, S0, G0, J0 = [
        limit(row, n, weights)
        for row, n in zip((A, P, D, s3, G, J), (4, 4, 3, 2, 6, 7))
    ]
    F = l**2 + kap/4
    gv = solve_linear(A0, gamma, 2*U)
    av = solve_linear(P0.subs(gamma, gv), a0, -yy*U**2)
    assert sp.cancel(av - (xx-r-F/U)) == 0
    wv = solve_linear(S0.subs(a0, av), W, 2*U)
    hv = solve_linear(D0.subs(a0, av), h, U**2)
    assert sp.cancel(wv + yy*F**2/(2*U**2)) == 0
    assert sp.cancel(hv + l*yy*(3*kap+20*l**2)/(12*U**2)) == 0

    def reduce(poly):
        return sp.cancel(poly.subs(gamma, gv).subs(a0, av).subs({W: wv, h: hv}))

    assert sp.cancel(reduce(J0) - 5*l*U**2*yy*(3*kap+4*l**2)/12) == 0
    gbase = reduce(G0).subs(l, 0)
    assert sp.cancel(gbase - U*yy*(8*delta*U**2+37*kap**2)/192) == 0

    # First nonzero corrections are analytic in 1/K.
    def next_row(row, d):
        return limit(row, d, (0, 1, 0, 1, 1, -1)).subs(kap, 1)

    for row, n, ref in [(A, 2, A0), (P, 2, P0), (s3, 1, S0), (G, 3, G0)]:
        assert sp.expand(next_row(row, n) - ref.subs({l: 0, kap: 1})) == 0
    aa = av.subs({l: 0, kap: 1})
    gg = gv.subs({a0: aa, kap: 1})
    ww = wv.subs({l: 0, kap: 1})

    def new(row, d):
        return sp.cancel(next_row(row, d).subs({a0: aa, gamma: gg, W: ww}))

    hh = solve_linear(new(D, 1), h, U**2)
    ll = solve_linear(new(J, 3).subs(h, hh), l, 5*U**2*yy/4)
    kk = new(k, 1)
    assert kk == U*yy/3
    mu = sp.cancel(new(Z, 3).subs(l, ll)/kk)
    hl = sp.cancel(zz + (aa-xx)*yy + new(Lam, 0).subs(l, ll)*kk/(2*U*ww))
    assert sp.cancel(hl.diff(s7) + 56*U**2/15) == 0
    assert sp.cancel(mu.diff(s7) - 12*U**3/(5*yy)) == 0
    coeff = (-8*s10 + 16*s12*(xx-r) + 12*s7/yy - 12*s9*(xx-r)/yy
             -8*xx**3 + 16*xx**2*r - 9*xx*r**2 + r**3)/5 + 4*yy**2/9
    desired = sp.Rational(19, 20) + 37*U*(7*r-5*xx)/80 + U**3*coeff
    assert sp.cancel(mu - desired + sp.Rational(3, 320)*(8*delta*U**2+37)) == 0
    print("Degenerate axis: initial Jacobian pivots and both S7 slopes OK.")
    print("Two S0/K^2 limits sum to 19/10.")


if __name__ == "__main__":
    small_axes()
    degenerate()
