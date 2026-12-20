"""Fixed positive compact interval of K and unbounded quartic coefficients.

Pass the pinned degree32/synthesis directory (ebd7f530) as argument.
Uses its polynomial builders, not the old unbounded-target conclusions.
"""
from itertools import combinations
from pathlib import Path
import sys

import sympy as sy
from flint import fmpq, fmpz_mpoly_ctx

from division import W, e, cv
from constant_fibre import (s3, A, D, P, G, J, Jw, Z, k, K, L, u, w, g,
                            p, beta, a, b, x, y, z, one, names, B, S,
                            ring, solve65, substitute)

sys.path.insert(0, str(Path(sys.argv[1]).resolve()))
import a_uniform_axis as old
from a_quadratic_quartic import solve, phys
from a_quadratic_line import ke

assert __debug__
rows = [s3, A, D, P, G, J, Jw]
degree = [2, 3, 3, 3, 5, 5, 5]
off = {n: 0 for n in names[10:]}
l, U, V, g0, c = sy.symbols("l u w g c")


def bridge():
    g4 = solve65(cv(W, e, 4) + g)
    args = [one, -u, -w, L, g4, b, a,
            *(S[i] for i in range(15)), *(B.get(i, 0 * one) for i in range(3, 16)),
            K, *([0 * one] * 5)]
    R = [f.compose(*args) for f in old.E]
    assert [i for i, f in enumerate(old.E) if f.derivative(7)] == [4]
    assert R[4].derivative(25) == -k
    assert R[0] == s3 and R[1] == A and R[2] == D + (x - 2*a)*s3
    d = dict(s3=S[3]+s3, s2=S[2]+A, s1=S[1]+D)
    assert substitute(R[3], **d) == P
    d["B7"] = B[7] - P
    for i, f in enumerate([Z, 2*G, -2*J, -2*Jw], 4):
        assert substitute(R[i] - f, **d) == 0
    print("E0..E7 linked. S0 occurs only in E4, with coefficient -k.")


def spoly(f):
    """Four variables after specialization."""
    assert all(not any(t[:2] + t[6:]) for t in f.monoms())
    return sum(sy.Rational(str(q))*l**m[2]*U**m[3]*V**m[4]*g0**m[5]
               for m, q in f.to_dict().items())


def mixed():
    # a=1, b nonzero, c=b^2, w=b*V.
    polys = []
    for f, parity in zip(rows, [1, 0, 1, 1, 1, 1, 0]):
        result = 0
        for m, q in f.subs({**off, "a": 1}).to_dict().items():
            assert (m[1]+m[4]) % 2 == parity
            result += (sy.Rational(str(q))*c**((m[1]+m[4])//2)
                       * l**m[2]*U**m[3]*V**m[4]*g0**m[5])
        polys.append(result)
    # A pole of g gives u,w -> 0, hence g*u and g*w are known.
    gu = -polys[1].subs({U: 0, V: 0})/2
    gw = -polys[2].subs({U: 0, V: 0})/2
    pole = [sy.expand(polys[i].subs({U: gu/g0, V: gw/g0})).coeff(g0, n)
            for i, n in ((0, 0), (3, 1), (4, 1))]
    assert sy.expand(pole[1]-4*(5-6*l-c)) == 0
    assert sy.gcd(pole[0].subs(c, 5-6*l), pole[2].subs(c, 5-6*l)).is_number
    for var, val, gens in ((U, 0, [V, g0, c, l]),
                           (l, sy.Rational(5, 2), [V, g0, U, c])):
        assert list(sy.groebner([f.subs(var, val) for f in polys], *gens,
                                order="grevlex", domain=sy.QQ)) == [1]
    ww = sy.solve(polys[0], V)[0]
    gg = sy.solve(polys[1], g0)[0].subs(V, ww)
    ctx = fmpz_mpoly_ctx.get(["c", "u", "l"])
    _, uu, ll = ctx.gens()

    def eliminate(f):
        num, den = sy.cancel(f.subs(g0, gg).subs(V, ww)).as_numer_denom()
        assert len(sy.Poly(den, U).terms()) == 1 and den.free_symbols <= {U}
        return ctx.from_dict({t: int(q) for t, q in sy.Poly(num, c, U, l).terms()})

    d1, p7, gg1, jj = map(eliminate, polys[2:6])
    cuts = []
    for t, i, j, deg in [(p7, 14, 4, (14, 22)),
                         (gg1, 26, 10, (21, 33)), (jj, 25, 8, (25, 36))]:
        val = d1.resultant(t, 0)
        factor = uu**i * (2*ll-5)**j
        r = val // factor
        assert r*factor == val and r.degrees()[1:] == deg
        cuts.append(r)
    for i, h in ((1, ll-1), (2, uu-1)):
        t = cuts[0].resultant(cuts[1], i).gcd(cuts[0].resultant(cuts[2], i))
        assert t and t == t.leading_coefficient()*h**28
    end = sy.groebner([f.subs({l: 1, U: 1}) for f in polys],
                      V, g0, c, order="lex", domain=sy.QQ)
    assert list(end) == [3*c+V+1, 5*c+g0+1, c**2]
    print("Mixed finite chart: two 28th powers, c^2=0.")


def linear_finite():
    co = {**off, "a": 0, "b": 1}
    polys = [spoly(f.subs(co)) for f in rows]
    assert list(sy.groebner(polys, l, g0, V, U, order="lex", domain=sy.QQ)) == [
        l-V/2, g0-V**2/4, U-1]
    det = sy.Matrix([[spoly(f.derivative(i).subs(co)) for i in (3, 4, 5, 0, 10)]
                     for f in rows[:5]]).subs({U: 1, V: 2*l, g0: l**2}).det()
    assert sy.expand(det) == 64*l**8
    assert sy.gcd(1+28*l+140*l**2+140*l**3+14*l**4,
                  19+224*l+350*l**2-112*l**3-42*l**4) == 1
    # Reuse the pinned series solver, with the first 38 slots of old.V
    # temporarily holding division.py variables instead of the old names.
    wt = {0: 2, 2: 1}
    for j in range(15):
        if j in S:
            wt[S[j].monoms()[0].index(1)] = 16-j
    for j, v in B.items():
        wt[v.monoms()[0].index(1)] = 18-j
    src = [old.V.from_dict({(*m, 0, 0, 0): q
                            for m, q in f.subs({"b": 1}).to_dict().items()})
           for f in rows]
    o, zz = old.o, old.zz
    init = {3: o, 4: zz, 5: zz, 10: zz}
    inv = [[zz, zz, o/2, zz], [o/2, zz, zz, zz],
           [zz, -o/2, zz, o/2], [zz, -2*o, zz, o]]
    vals, out, _ = solve(src, wt, 12, init, inv)
    assert not any(vals[3][:11]) and not any(out[4][:10]) and not any(out[5][:12])
    f, h = old.v[:3:2]
    freeze = {i: 0 for i in wt if i not in (0, 2)}
    assert out[4][10].subs(freeze) == -8*f*(
        h**8 + 28*h**6*f + 140*h**4*f**2 + 140*h**2*f**3 + 14*f**4)
    assert out[5][12].subs(freeze) == 4*f**2*(
        19*h**8 + 224*h**6*f + 350*h**4*f**2 - 112*h**2*f**3 - 42*f**4)
    print("Linear dominant, bounded L: line, pivot and weights 11/10/12.")


def large_L():
    def part(f, m):
        return ring.from_dict({j: v for j, v in f.to_dict().items()
                               if sum(j[2:5])+2*j[5] == m}).subs({"L": 1})

    for linear in (True, False):
        if linear:
            fixed = {**off, "a": 0, "b": 1, "u": 0}
            main, omit, cols = V, 2, [3, 13, 11]
            expected = 4*V**4*(V-2)**3
        else:
            fixed = {**off, "a": 1, "b": 0, "w": 0}
            main, omit, cols = U, 1, [4, 12, 11]
            expected = U**4*(U-2)**3
        matrix = []
        for i, (f, m) in enumerate(zip(rows, degree)):
            if i == omit:
                continue
            top, lower = part(f, m), part(f, m-1)
            # Each leading polynomial vanishes after setting the first
            # three small coordinates to zero, including the j shift.
            zero = 0 * one
            partial = dict(a=x*fmpq(1, 4), b=one, u=zero) if linear else dict(
                a=one, b=y*fmpq(1, 4), w=zero)
            assert not substitute(top, z=3*x*y*fmpq(1, 4), **partial)
            if not linear:
                lower = lower.derivative(12) + lower.derivative(1)*fmpq(1, 4)
            row = [spoly(h.subs(fixed)) for h in
                   [*(top.derivative(j) for j in cols), lower]]
            matrix.append([sy.cancel(main**2*sy.sympify(v).subs(g0, 2/main)) for v in row])
        mat = sy.Matrix(matrix)
        minors = [mat[list(i), :].det() for i in combinations(range(6), 4)]
        assert sy.gcd_list(minors).expand() == expected.expand()
    # For |g|/L^2 unbounded use a row without the top L weight.
    F = 2*(g + K*fmpq(1, 4))*G - g*(g-3*L**2-K*fmpq(1, 4))*(beta*A-p*D)
    assert max(sum(j[2:5])+2*j[5] for j in F.monoms()) == 6
    assert F.degrees()[5] == 2
    lead = part(F, 6).subs({"u": 0, "w": 0}).derivative(5).derivative(5)*fmpq(1, 2)
    assert lead.subs({**off, "a": 0, "b": 1}) == -24
    assert (lead.derivative(12)+lead.derivative(1)*fmpq(1, 4)).subs(
        {**off, "a": 1, "b": 0}) == -6
    print("Large L: maximal minors and two pole coefficients.")


def large_u():
    active = (s3, A, D, P, G+4*L*u*D)
    # u has weight one, L weight h, w weight 2h-1, g weight one.
    def cut(f, h, n):
        v = f.subs({"a": 1})
        wt = lambda m: h*m[2] + n*(m[3] + m[5]) + (2*h-n)*m[4]
        top = max(map(wt, v.monoms()))
        fv = ring.from_dict({m: c0 for m, c0 in v.to_dict().items() if wt(m) == top})
        return top, fv
    for h, n, ex in ((0, 1, [0, 2, 2, 2, 3]), (1, 2, [2, 4, 4, 4, 6]),
                     (2, 3, [4, 6, 6, 7, 11])):
        assert [cut(f, h, n)[0] for f in active] == ex
    assert cut(D, 0, 1)[1] == cut(D, 1, 2)[1] == (3*b-y)*u**2
    assert cut(P, 2, 3)[1] == 3*(y-4*b)*u*L**2
    for i, value in ((0, 0), (1, 0), (2, 0), (3, 0), (4, fmpq(-29, 4))):
        f = cut(active[i], 1, 2)[1]
        assert f.subs({**off, "L": 1, "u": -1, "g": fmpq(1, 2),
                       "b": 1, "y": 3, "w": fmpq(-3, 2)}) == value
    print("Oversized u: Newton weights and final coefficient -29/4.")


def quadratic_finite():
    co = {**off, "a": 1, "b": 0, "u": 0, "g": 0}
    axis = [sy.cancel(spoly(f.subs(co))/V) for f in rows[2:]]
    assert V**2 in list(sy.groebner(axis, V, l))
    off0 = {**off, "a": 1, "b": 0, "w": 0}
    mat = sy.Matrix([[spoly(f.derivative(i).subs(off0)) for i in (4, 1, 12)]
                     for f in rows])
    high = spoly(A.subs(off0))
    # A pole of g. Use g*u and g*w from D2 and D1.
    yy = sy.Symbol("y")
    gu = -high.subs(U, 0)/2
    gw = -(mat[2, 1]+yy*mat[2, 2]).subs(U, 0)/2
    test = []
    for i, power in ((0, 0), (3, 1), (4, 1)):
        h = (mat[i, 0]*gw/g0+mat[i, 1]+yy*mat[i, 2]).subs(U, gu/g0)
        h = sy.expand(h).coeff(g0, power)
        test.append([h.subs(yy, 0), h.coeff(yy, 1)])
    t = sy.Matrix(test)
    assert sy.gcd_list([t[list(index), :].det() for index in combinations(range(3), 2)]) == 1
    # At finite g, the shared factor is the possible line.
    minors = [sy.expand(mat[list(index), :].det())
              for index in combinations((0, 2, 3, 4, 5), 3)]
    slices = [sy.exquo(sy.resultant(high, v, g0), U-2*l+1) for v in minors[:5]]
    den = sy.gcd_list([sy.resultant(slices[0], v, l) for v in slices[1:]])
    assert sy.Poly(den, U).monic().as_expr() == sy.expand(U**16*(U-1)**28)

    def specialized(t):
        return list(sy.groebner([f.subs(U, t) for f in [high, *minors]],
                                g0, l, order="lex", domain=sy.QQ))

    assert specialized(0) == [g0+sy.Rational(1, 4), l-sy.Rational(1, 2)]
    assert specialized(1)[1] == sy.expand((l-1)**5)
    assert sy.expand(high.subs(U, 2*l-1)-2*(2*l-1)*(g0-l**2+3*l-1)) == 0
    line = mat.subs({U: 2*l-1, g0: l**2-3*l+1})
    assert (line*sy.Matrix([-1, 1, 4])).applyfunc(sy.expand) == sy.zeros(7, 1)
    div = sy.gcd_list([line[list(i), :2].det() for i in combinations(range(7), 2)])
    assert set(sy.solve(div, l)) == {1}
    print("Quadratic dominant, bounded L: g pole and entire residual line.")


def last_point():
    # H6 = 2 H4 + t^2 H*. Never impose H4=0 on an actual branch.
    t, yy = old.v[0], old.v[5]
    src = [old.sub(pp, {1: -1-2*t+yy, 3: old.o+t}) for pp in ke[:7]]
    weights = {**phys, 0: 2, 5: 4, 35: 12, 38: 3, 34: 5}
    init = {2: old.zz, 4: old.zz}
    _, rr, _ = solve(src, weights, 17, init, [[-old.o/2, old.zz], [old.zz, -old.o/2]])
    seq = [rr[2], [2*i+j for i, j in zip(rr[2], rr[3])], rr[4], rr[5],
           [i-2*j for i, j in zip(rr[6], rr[4])]]
    orders = (11, 13, 15, 15, 17)
    assert all(not any(z[:h]) and z[h] for z, h in zip(seq, orders))
    X, Y, Q, S0, T = sy.symbols("X Y Q S D")
    def poly(pp):
        val = pp.subs({**{j: 0 for j in phys if j != 20}, 34: 0})
        return sum(sy.Rational(str(v))*X**m[0]*Y**m[5]*Q**m[38]*S0**m[20]*T**m[35]
                   for m, v in val.to_dict().items())
    heads = [poly(v[h]) for v, h in zip(seq[:4], orders)]
    assert list(sy.groebner([f.subs({Q: 1, S0: 0}) for f in heads],
                            T, Y, X, order="grevlex", domain=sy.QQ)) == [1]
    m = sy.Matrix(heads).jacobian([Q, S0]).subs({Q: 0, S0: 0})
    assert list(m.subs({X: 1, Y: 0, T: 0})[0, :]) == [-1, 0]
    for cut, answer in [({X: 1}, [Y, T]), ({X: 0, Y: 1}, [1]),
                        ({X: 0, Y: 0, T: 1}, [1])]:
        a0 = m.subs(cut)
        minors = [a0[list(k0), :].det() for k0 in combinations(range(4), 2)]
        assert list(sy.groebner(minors, Y, T, order="lex", domain=sy.QQ)) == answer
    print("Quadratic endpoint: four rows, Q chart and three two-column ranks.")


if __name__ == "__main__":
    bridge()
    large_u()
    large_L()
    linear_finite()
    quadratic_finite()
    last_point()
    mixed()
