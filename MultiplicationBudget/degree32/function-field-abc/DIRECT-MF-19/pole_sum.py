"""Exact change of rows and endpoint tests for POLE-SUM.md.
Run python -B pole_sum.py with python-flint and SymPy.
"""

import sympy as sp
from flint import fmpq, fmpq_mat

import fourteen
from constant_fibre import H4, T, beta, p
from constant_poles import center, high_ids
from division import B, K, L, S, a, b, names, one, product, ring, substitute, x, y

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")


def convert(f):
    """FOURTEEN at U=W=G=0, converted to DIVISION's variables."""
    args = [K, 0, 0, L, 0, b, a, *[S[j] for j in range(15)],
            *[B.get(j, 0) for j in range(3, 16)]]
    terms = {}
    for mon, coeff in f.to_dict().items():
        assert not any(mon[35:])
        exps = [0]*len(names)
        for i, power in enumerate(mon[:35]):
            if power:
                if not args[i]:
                    break
                exps[names.index(str(args[i]))] = power
        else:
            terms[tuple(exps)] = terms.get(tuple(exps), 0) + coeff
    return ring.from_dict(terms)


def residue(f, den):
    assert den[max(den)] == 1
    r = f.copy()
    for i in range(max(r), max(den)-1, -1):
        c = r.get(i, 0)
        for j, d in den.items():
            k = i-max(den)+j
            r[k] = r.get(k, 0)-c*d
    return r.get(max(den)-1, 0)


def compare():
    E, A, B1, Y = map(convert, fourteen.equations()[0][:4])
    la, e0, u, w, v = (q.subs({'s0': 0}) for q in center)
    e = {4: one, 2: a, 1: b}
    assert T == residue(S, product(e, product(e, e)))
    d0 = 2*T*L-residue(S, product(e, e))-B[15]
    F = T*(L**2-K*H4)-residue(S, e)+residue(product(e, B), S)
    assert d0 == -2*la and F == e0+L*d0

    def reduced(h):
        return substitute(substitute(h, B11=B[11]-e0), B15=B[15]-2*la)

    assert E == e0 and A == u
    assert not reduced(B1-w) and not reduced(Y-v-beta*u-p*w)
    C = beta*A-p*B1
    assert Y.derivative(names.index('B7')) == 1
    assert all(not f.derivative(names.index('B7')) for f in (F, d0, C, A, B1))
    assert A.degrees()[2] <= 3
    assert all(int(m[2])+2*int(m[10]) <= 3 for m in A.to_dict())
    # Three tests at actual centers, differentiating K with R held fixed.
    for seed, expected in zip((2, 3, 4), [631190, fmpq(3003551685, 64), 615245568]):
        pt = [fmpq(seed)]*len(names)
        pt[0] = pt[1] = fmpq(0)
        for index, row in zip(high_ids, center):
            pt[index] = fmpq(0)
            pt[index] = -row(*pt)/row.derivative(index)(*pt)
        new_num = p*Y-T*A
        assert all(not f(*pt) for f in [*center, F, d0, C, new_num])
        assert p(*pt)

        def det(rows, cols):
            mat = []
            for row in rows:
                r = [row.derivative(k)(*pt) for k in cols]
                r[cols.index(10)] -= sum(pt[i]*row.derivative(i)(*pt)
                                         for i in range(26, len(names)))/pt[10]
                mat.append(r)
            return fmpq_mat(mat).det()

        jc = det(center, (0, 1, 2, 10, 25))
        j4 = det([F, d0, C, new_num], (10, 2, 1, 0))/p(*pt)
        assert jc == -j4 == expected
    print("Exact rows, K derivatives, and Jc = -J4 at three centers OK.")
    return F, d0, C, A, Y


def affine(F, d0, C, A, Y):
    zero = lambda f: substitute(f, a=x*H4, b=y*H4)
    assert not zero(C)
    assert zero(C.derivative(1)) == -4*zero(A)
    assert p.derivative(0) == -4 and not p.derivative(1)
    assert zero(d0.derivative(2)) == 2*zero(T)
    assert not zero(F - T*(L**2-K*H4) - (F-T*(L**2-K*H4)).subs({'L': 0}))
    deriv = lambda row: row.derivative(10)
    assert deriv(zero(F)) == -zero(T)*H4
    assert not zero(Y).derivative(2).derivative(2).derivative(2).derivative(2)
    print("Affine p=beta=0: determinant pivots and cubic coefficients OK.")


def signs(poly, old, new, brackets):
    l = sp.Symbol('L')
    f = sp.Poly(poly, l, domain='QQ')
    fo = sp.Poly(old, l, domain='QQ')
    fn = sp.Poly(new, l, domain='QQ')
    assert f.gcd(fo*fn).degree() == 0
    assert f.count_roots(-sp.oo, sp.oo) == len(brackets)
    prev = -sp.oo
    for u, v, sgn in brackets:
        assert prev < u < v and f.eval(u)*f.eval(v) < 0
        assert not (fo*fn).count_roots(u, v)
        assert sgn*fo.eval(u) > 0 and sgn*fn.eval(u) > 0
        prev = v


def infinity(A, Y):
    """Reuse the endpoint charts from a-g-boundary, testing the new row."""
    symbols = sp.symbols(" ".join(names))
    to_sym = lambda f: sp.sympify(str(f).replace("^", "**"),
                                   locals=dict(zip(names, symbols)))
    aa, bb, l, kk, yy, rr = [symbols[j] for j in (0, 1, 2, 10, 12, 26)]
    physical_zero = {i: 0 for i in (11, 13, *range(14, 26), *range(27, len(names)))}
    Ap = to_sym(A.subs(physical_zero))
    old = to_sym(Y.subs(physical_zero))
    new = sp.cancel(old-to_sym(T.subs(physical_zero))*Ap/to_sym(p.subs(physical_zero)))
    R = sp.Rational
    # e=+/-1, b^2=e*s. Divide Y by e*b and eliminate e^2 and b^2.
    def balanced(poly, ss, zz, kn, ro, rn, intervals):
        for ee in (1, -1):
            for f0, target in [(old, ro), (new, rn)]:
                q = sp.cancel(f0.subs({rr: aa*bb*zz, yy: 0, kk: kn})/(aa*bb))
                q = sp.expand(q).subs(bb**2, aa*ss).subs(aa, ee)
                assert not q.has(bb)
                assert not sp.rem(q-target, poly, l)
        signs(poly, ro, rn, intervals)

    balanced(216*l**3-588*l**2+558*l-193, 5-6*l, 0, (12*l**2-60*l+44)/3,
             544*(3*l**2+9*l-11)/27, 340*(3*l**2+9*l-11)/27,
             [(R(15, 13), R(22, 19), 1)])
    balanced(324*l**4-300*l**3-884*l**2+750*l-39,
             (3-6*l**2)/5, -(24*l**2-120*l+88)/5, 0,
             2*(15720*l**3-32576*l**2+12270*l+2373)/135,
             (20640*l**3-42274*l**2+15900*l+2937)/135,
             [(R(-18, 11), R(-31, 19), -1), (R(1, 18), R(1, 17), 1),
              (R(3, 4), R(28, 37), -1), (R(7, 4), R(72, 41), 1)])
    # Quadratic dominance. Divide Y by e*rho^3*S13, represented by e*y.
    def quadratic(poly, v, zn, kn, ro, rn, intervals):
        for ee in (1, -1):
            for f0, target in [(old, ro), (new, rn)]:
                q = sp.expand(f0.subs({rr: aa*yy*zn, bb: yy*v, kk: kn}).subs(aa, ee))
                assert not q.coeff(yy, 0)
                assert not sp.rem(q.coeff(yy, 1)/ee-target, poly, l)
        signs(poly, ro, rn, intervals)

    quadratic(216*l**3-348*l**2+198*l-37, (-108*l**2+84*l+5)/136, 0,
              (12*l**2-12*l+4)/3, (84*l**2-84*l+23)/9, 5*(84*l**2-84*l+23)/72,
              [(R(0), R(1), 1)])
    quadratic(36*l**4-60*l**3+20*l**2+6*l-3, (54*l**3-54*l**2-3*l+14)/48,
              (18*l**2-30*l+11)*(18*l**2-3*l-2)/12, 0,
              -(198*l**3-288*l**2+123*l-13)/24, -(144*l**3-198*l**2+78*l-7)/24,
              [(R(-16, 47), R(-1, 3), 1), (R(16, 15), R(15, 14), -1)])

    # In the linear chart keep the B14 term, of order rho rather than rho^2.
    def linear_face(f, degree):
        out = {}
        for m, cf in f.to_dict().items():
            wt = 2*m[0]+m[2]+68*m[10]
            wt += sum(m[names.index(str(s))]*4*(16-i) for i, s in S.items() if i < 15)
            wt += sum(m[names.index(str(s))]*4*(15-i) for i, s in B.items())
            assert wt >= degree
            if wt == degree:
                out[m] = cf
        return to_sym(ring.from_dict(out)).subs({aa: R(3, 2), bb: 1, l: 1, rr: 4})

    assert linear_face(A, 2) == R(3, 2) and linear_face(Y, 2) == -8
    assert linear_face(T, 2) == 18 and linear_face(p, 2) == -6
    print("Two balanced, two quadratic, and the linear direction checked.")


if __name__ == "__main__":
    F, d0, C, A, Y = compare()
    affine(F, d0, C, A, Y)
    infinity(A, Y)
