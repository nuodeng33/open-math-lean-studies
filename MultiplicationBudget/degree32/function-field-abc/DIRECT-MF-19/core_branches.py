"""Large K above the flag scale: real centers, indices and resonant exclusion."""

from itertools import combinations

import sympy as sp
from flint import arb, arb_mat, ctx, fmpq, fmpq_poly
from constant_fibre import Lam, Z, k
from division import S, names, ring, substitute
from large_core import (A, D, G, H4, J, Jw, K, L, P, X, a, axis, b, cut, det, dev,
                        flat, gamma, l, make_mat, matrix, off, one, polynomial_matrix,
                        rat, s3, symbolic, u, w, x, y, z, zero)

if not __debug__:
    raise RuntimeError("Assertions required.")


def slope(f, d, first=True, e=1):
    small = 4 if first else 3
    args = {**off, small: 0, 10: 1}
    if first:
        f = substitute(f, a=e*one, b=(y-dev)*H4, z=z+3*x*y*H4, u=e*u)
    else:
        f = axis(f, False)
    top = cut(f, d)
    low = cut(f, d-1)
    col = low.derivative(12) if first else -low*H4
    return sp.Matrix([[symbolic(v.subs(args)) for v in
                       [top.derivative(i) for i in (small, 25, 11)] + [col]]])


def matrices():
    mat = make_mat(matrix(True), False)
    for i, (f, d, sign) in enumerate(zip((s3, D, P, G, J), (2, 3, 3, 5, 5), (-1, 1, -1, -1, 1))):
        assert slope(f, d, True, -1)*sp.diag(1, 1, -1, 1) == sign*mat[i, :]
    for f, d in ((Z, 5), (k, 1), (Lam, 1)):
        assert slope(f, d, True, -1)*sp.diag(1, 1, -1, 1) == -slope(f, d)
        diff = slope(f, d) - slope(f, d, False)
        assert (diff+(2*mat[3, :] if f == Z else sp.zeros(1, 4))) == sp.zeros(1, 4)
    assert mat.subs({X: -X, l: -l})*sp.diag(1, -1, -1, 1) == sp.diag(-1, 1, 1, 1, 1)*mat
    assert slope(Z, 5).subs({X: -X, l: -l})*sp.diag(1, -1, -1, 1) == slope(Z, 5)
    return mat


def fp(poly):
    """Univariate rational polynomial."""
    return fmpq_poly([fmpq(str(c)) for c in reversed(sp.Poly(poly, l).all_coeffs())])


def flat_face(first):
    f = cut(axis(flat, first), 6)
    if first:
        f = f.derivative(12)
    return symbolic(f.subs({**off, (4 if first else 3): 0, 10: 1}))


def size_bounds(first):
    other = 4 if first else 3
    f = cut(axis(flat, first), 6)
    if first:
        f = f.derivative(12)
    assert f.subs({**off, 3: 0, 4: 0}).derivative(5).derivative(5)/2 == (
        (-6 if first else -24)*(L**2+K*H4))
    for row, d, h0 in zip((s3, D if first else A, P, G, J if first else Jw),
                          (2, 3, 3, 5, 5), (0, -1, 0, 0, 1)):
        f = axis(row, first)
        if row != s3:
            assert not cut(f, d).subs({2: 0, 3: 0, 4: 0})
        for m in f.monoms():
            i = d-sum(m[2:5])-2*(m[5]+m[10])
            h = (1 if first else -1)*(m[3]-m[4])-m[25]-h0
            controlled = m[11]+m[25]+m[other] > 0
            assert i >= 0 and h <= 3
            if not i:
                assert controlled and h <= 0
            if i == 1:
                if controlled or row == P:
                    assert h <= 2
                if row == P and h == 2:
                    assert not m[25] and not m[other]
                if row == s3:
                    assert h <= 0
    print("Displacement bounds and g pole:", "quadratic" if first else "linear")


def zero_main(mat):
    assert flat_face(False) == 4*flat_face(True)
    assert sp.factor(flat_face(True).subs({X: 0, l: 0})+3*gamma*(gamma-rat(1, 4))/2) == 0
    for g0 in (0, rat(1, 4)):
        c = (2*g0+rat(1, 2))/3
        m = mat.subs({l: c*X, gamma: g0})
        m1 = sp.Matrix.hstack(m[:, 0], (m[:, 1]+3*m[:, 2]).diff(X), m[:, 3]).subs(X, 0)
        assert m1[[1, 2, 4], :].det()
    print("Two vanishing-amplitude rank tests OK.")


def qpoly(m):
    return sp.sympify(str(m).replace("^", "**"), locals={'X': X, 'l': l})


def roots(mat):
    xx, _, mm = polynomial_matrix(mat)
    minors = [det([mm[i] for i in idx], range(4))/xx**n
              for idx, n in zip(combinations(range(5), 4), (6, 5, 6, 4, 4))]
    d = 0*xx
    for i in (0, 2, 3, 4):
        d = d.gcd(minors[1].resultant(minors[i], 0))
    factors = {int(f.degrees()[1]): (f, n) for f, n in d.factor()[1] if f.degrees()[1] > 2}
    assert set(factors) == {12, 54}
    assert d.degrees()[1] == 110
    for f, n in d.factor()[1]:
        if f.degrees()[1] <= 2:
            assert (f, n) in [(d.context().gen(1), 14),
                              (4*d.context().gen(1)**2+1, 1), (4*d.context().gen(1)**2+3, 14)]
    # At l=0 the first minor can have nonzero roots. All five must vanish.
    d0 = 0*xx
    for f in minors:
        d0 = d0.gcd(f.subs({'l': 0}))
    assert d0 == d0.leading_coefficient()*xx**int(d0.degrees()[0])
    f, g = map(qpoly, minors[:2])
    sub = sp.Poly(sp.subresultants(f, g, X)[-2], X)
    assert sub.degree() == 1
    num, den = fp(-sub.TC()), fp(sub.LC())
    result = []
    for degree in (12, 54):
        poly = qpoly(factors[degree][0])
        m = fp(poly)
        assert m.gcd(m.derivative()).degree() == 0
        gcd, inv, _ = den.xgcd(m)
        assert gcd == 1
        xval = num*inv % m
        assert xval.gcd(m).degree() == 0

        def red(f):
            h = fmpq_poly()
            for c in sp.Poly(sp.cancel(f).as_numer_denom()[0], X).all_coeffs():
                h = (h*xval + fp(c)) % m
            return h

        assert all(not red(qpoly(f)) for f in minors)
        gg = 2*l*(l**2+rat(3, 4))/X-rat(1, 4)
        if degree == 12:
            for i in combinations(range(5), 3):
                assert not red(mat[list(i), :3].subs(gamma, gg).det())
            assert red(flat_face(True).subs(gamma, gg)).gcd(m).degree() == 0
        else:
            assert red(mat[:3, :3].subs(gamma, gg).det()).gcd(m).degree() == 0
            assert red(mat[:3, [0, 1, 3]].subs(gamma, gg).det()).gcd(m).degree() == 0
        intervals = sp.Poly(poly, l).intervals(eps=rat(1, 10**100))
        assert len(intervals) == (2 if degree == 12 else 10)
        if degree == 54:
            result = [br for br, n in intervals if br[0] > 0]
            assert len(result) == 5
    print("Degree 12 excluded; 54 simple candidates, ten real.")
    return result, num, den


def orientations(mat, intervals, num, den):
    ctx.prec = 420
    W, C, h = sp.symbols("W C h")
    v = sp.Matrix([W, C, h, 1])
    f = mat*v
    sys = sp.Matrix([f[0], -4*l*(l**2+rat(3, 4)) + 2*(gamma+rat(1, 4))*X, *f[1:]])
    grad = sys.jacobian([h, C, l, X, W, gamma])
    signs = []
    sg = lambda q: 1 if q > 0 else -1 if q < 0 else 0
    for lo, hi in intervals:
        t = arb(str((lo+hi)/2)) + arb(0, str((hi-lo)/2))
        def ev(f):
            out = arb(0)
            for a0 in reversed(f.coeffs()):
                out = out*t+arb(a0)
            return out
        x0 = ev(num)/ev(den)
        g0 = 2*t*(t**2+arb(3)/4)/x0-arb(1)/4
        args = (x0, t, g0, arb(0), arb(0), arb(0))
        def value(r):
            out = arb(0)
            for m, q in sp.Poly(r, X, l, gamma, W, C, h).terms():
                a0 = arb(str(q))
                for z0, j0 in zip(args, m):
                    if j0:
                        a0 *= z0**int(j0)
                out += a0
            return out
        def ball(M):
            return arb_mat([[value(r) for r in row] for row in M.tolist()])
        v0 = ball(mat[:3, :3]).solve(-ball(mat[:3, 3]))
        w0, c0, h0 = [v0[i, 0] for i in range(3)]
        args = (x0, t, g0, w0, c0, h0)
        jac = ball(grad).det()
        k0, z0, lam = [value((slope(f, d)*v)[0]) for f, d in ((k, 1), (Z, 5), (Lam, 1))]
        d0 = 4*(h0-3*c0)*x0*w0
        assert all(sg(q) for q in (x0, w0, h0, jac, k0, z0, d0+2*lam*k0, d0+2*k0*(k0+2*lam)))
        signs.append(tuple(sg(q) for q in (x0, h0, jac, k0, z0, -x0*h0*jac*z0)))
    print("X h det k Z contribution", signs)
    assert sum(q[-1] for q in signs) == -1


def regularized(f, degree, quad, main=False):
    # K now means K/L^2. L stands for t=1/L and v for rho.
    # On the quadratic chart scale b,w by y and also divide odd targets by y.
    out = {}
    for mm, q in f.to_dict().items():
        m = list(map(int, mm))
        assert not any(m[6:10])
        t = degree-sum(m[2:5])-2*(m[5]+m[10])
        assert t >= 0
        m[2] = t
        if any(m[26:]):
            continue
        wt = sum((16-i)*m[names.index(str(S[i]))] for i in range(15))
        if quad:
            wt += 3*(m[1]+m[4]-(0 if main else 1))
            m[12] += m[1]+m[4]-(0 if main else 1)
            for i in (11, 16, 17, 20, 22, 24):
                m[12] += m[i]
            assert m[12] >= 0
            m[0] = 0
        else:
            m[1] = 0
        if wt > 4:
            continue
        assert wt in (0, 2, 3, 4)
        m[6] = wt
        out[tuple(m)] = out.get(tuple(m), 0)+q
    return ring.from_dict(out)


def escape_large_L(quad):
    fs = [regularized(f, d, quad, i == 0)
          for i, (f, d) in enumerate(zip((A, D, s3, flat, P, J if quad else Jw), (3, 3, 2, 6, 3, 5)))]
    if quad:
        data = {3: 2*one-L, 4: -L*H4, 1: H4, 5: one-3*L+L**2}
    else:
        data = {3: L, 4: 2*one, 0: zero, 5: one}
    cols = tuple(data)

    def cv(f):
        return f.compose(*(data.get(i, v) for i, v in enumerate(ring.gens())))

    def pick(f, n=0):
        return ring.from_dict({m[:6]+(0,)+m[7:]: v for m, v in f.to_dict().items()
                               if m[6] == n and m[10] == 0})

    base = [cv(f) for f in fs]
    assert not any(pick(h) for h in base)
    mat = [[pick(cv(f.derivative(i))) for i in (*cols, 10)] for f in fs]
    q = det(mat[:4], range(4))
    assert q == (32*(L-1)**8*(L**2-3*L+1) if quad else 128*one)
    assert det(mat[:5], range(5))/q == (-L/4 if quad else L)
    assert det(mat[:4]+[mat[5]], range(5))/q == (-L*(L-2)*(5*L-4)/8 if quad else 4*L)

    def remove(vals):
        aug = [r[:4]+[z] for r, z in zip(mat, vals)]
        delta = []
        for j in range(4):
            # det() includes the sign of the column indices in ascending order.
            idx = list(range(4))
            idx[j] = 4
            delta.append((-1)**j*det(aug[:4], idx))
        assert all(sum(r[i]*delta[i] for i in range(4)) == -q*r[4] for r in aug[:4])
        assert not any(det(aug[:4]+[r], range(5)) for r in aug[4:])
        return delta

    d2 = remove([pick(f, 2) for f in base])
    remove([pick(f, 3) for f in base])
    d4 = []
    for f, ff in zip(fs, base):
        y4 = pick(ff, 4)*q**2
        for i, z in zip(cols, d2):
            y4 += pick(cv(f.derivative(i)), 2)*z*q
            for j, w0 in zip(cols, d2):
                y4 += pick(cv(f.derivative(i).derivative(j)))*z*w0/2
        d4.append(y4)
    remove(d4)
    print("Large L, rho orders through 4, full t:", "quadratic" if quad else "linear")


if __name__ == '__main__':
    size_bounds(False)
    size_bounds(True)
    mat = matrices()
    zero_main(mat)
    orientations(mat, *roots(mat))
    escape_large_L(False)
    escape_large_L(True)
