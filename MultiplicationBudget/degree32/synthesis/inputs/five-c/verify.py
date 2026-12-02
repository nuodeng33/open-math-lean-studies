"""Exact, bounded checks for the B circuit. Standard Python 3.9+ only."""

from fractions import Fraction as Q
from math import prod
from random import Random


def trim(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    return p


def coef(p, i):
    return p[i] if 0 <= i < len(p) else 0


def mono(i, a=1):
    return trim([0] * i + [a])


def add(*ps):
    return trim([sum(coef(p, i) for p in ps)
                 for i in range(max((len(p) for p in ps), default=0))])


def scale(a, p):
    return trim([a * t for t in p])


def mul(p, q):
    if not p or not q:
        return []
    r = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    return trim(r)


def divide(p, q):
    assert q and q[-1] == 1
    r = trim(p)
    quotient = [0] * max(0, (len(r) - len(q) + 1))
    while len(r) >= len(q):
        i, a = len(r) - len(q), r[-1]
        quotient[i] = a
        r = add(r, scale(-a, [0] * i + q))
    return trim(quotient), r


def linear(cs, ps):
    return add(*(scale(a, p) for a, p in zip(cs, ps)))


# A pair holds the value and one directional derivative of a polynomial.
def circ(theta, j=None):
    def lin(inds, ps):
        v = linear([theta[i] for i in inds], [p[0] for p in ps])
        d = add(linear([theta[i] for i in inds], [p[1] for p in ps]),
                *(p[0] for i, p in zip(inds, ps) if i == j))
        return v, d

    def plus(p, q):
        return add(p[0], q[0]), add(p[1], q[1])

    def times(p, q):
        return mul(p[0], q[0]), add(mul(p[0], q[1]), mul(p[1], q[0]))

    one, x = (mono(0), []), (mono(1), [])
    x2 = times(x, x)
    q4 = times(x2, plus(x2, lin([0], [x])))
    q8 = times(plus(q4, plus(x2, lin([1, 2], [x2, x]))),
               plus(q4, lin([1, 3], [x2, x])))
    e = [x, x2, q4]
    q12 = times(plus(q8, lin(range(4, 7), e)),
                plus(q4, lin(range(7, 9), e[:2])))
    w8 = e + [q8]
    q20 = times(plus(q12, lin(range(9, 13), w8)),
                plus(q8, lin(range(13, 16), e)))
    w12 = w8 + [q12]
    q32 = times(plus(q20, lin(range(16, 21), w12)),
                plus(q12, lin(range(21, 25), w8)))
    return lin(range(25, 33), [one] + w12 + [q20, q32])


def det_mod(mat, prime):
    def residue(a):
        a = Q(a)
        return a.numerator * pow(a.denominator, -1, prime) % prime

    rows = [[residue(a) for a in row] for row in mat]
    pivots = []
    sign = 1
    for i in range(len(rows)):
        pivot = next((j for j in range(i, len(rows)) if rows[j][i]), None)
        if pivot is None:
            return 0, pivots, sign
        if pivot != i:
            rows[i], rows[pivot] = rows[pivot], rows[i]
            sign *= -1
        a = rows[i][i]
        pivots.append(a)
        inv = pow(a, -1, prime)
        for j in range(i + 1, len(rows)):
            b = rows[j][i] * inv % prime
            rows[j][i:] = [(u - b * v) % prime
                           for u, v in zip(rows[j][i:], rows[i][i:])]
    return sign * prod(pivots) % prime, pivots, sign


def jacobian():
    point = [((i * i + 5 * i + 7) % 19) - 9 for i in range(33)]
    cols = [circ(point, j)[1] for j in range(33)]
    mat = [[coef(c, i) for c in cols] for i in range(33)]
    det, pivots, sign = det_mod(mat, 101)
    print("Original parameter order: g,a,b,c,u,v,w,z,s,t,lambda; vector order as in question")
    print("theta =", point)
    print("Jacobian mod 101:", det, "permutation sign:", sign, "pivots:", pivots)
    assert det
    out = circ(point)[0]
    assert coef(out, 32) == point[-1] and coef(out, 31) == 8 * point[0] * point[-1]
    # Each coordinate separately has degree at most eight in the gate formulas.
    # Recompute the columns using only values and degree-eight interpolation.
    for j in range(33):
        vals = []
        for t in range(9):
            y = list(point)
            y[j] += t
            vals.append(circ(y)[0])
        check = []
        for k in range(1, 9):
            vals = [add(right, scale(-1, left)) for left, right in zip(vals, vals[1:])]
            check = add(check, scale(Q((-1)**(k-1), k), vals[0]))
        assert check == cols[j]


# A series of order n is represented by its coefficients from loss 0 to n
# after factoring out the leading power of X.
def reverse_series(p, top, n):
    return [Q(coef(p, top - i)) for i in range(n + 1)]


def smul(a, b):
    return [sum(a[i] * b[k - i] for i in range(k + 1))
            for k in range(len(a))]


def sdiv(a, b):
    out = []
    for k in range(len(a)):
        out.append((a[k] - sum(out[i] * b[k - i] for i in range(k))) / b[0])
    return out


def ssqrt(a):
    assert a[0] == 1
    out = [Q(1)]
    for k in range(1, len(a)):
        out.append((a[k] - sum(out[i] * out[k - i] for i in range(1, k))) / 2)
    return out


def c3_for(p, A, B):
    d10 = Q(coef(p, 30) - A, 2)
    d9 = Q(coef(p, 29) - B, 2)
    c3 = (coef(p, 27) - 4 * A * d9 - 4 * B * d10 + 4 * A * B - 2 * d10 * d9) / 3
    return c3, d10 - A, d9 - B


def series_data(p, c):
    n = 17
    pr, cr = reverse_series(p, 32, n), reverse_series(c, 8, n)
    t = ssqrt(sdiv(pr, cr))      # sqrt(p/c), top 12
    h = sdiv(smul(cr, cr), t)    # c^2/t, top 4
    j = sdiv(cr, t)             # c/t, top -4
    z = -2 * t[13] / h[5]
    v2 = -t[14] - z * h[6] / 2
    v1 = -t[15] - z * h[7] / 2
    e15 = t[17] + z * h[9] / 2 + v2 * j[3] + v1 * j[2]
    mbase = add(list(reversed(t[:13])), scale(z / 2, list(reversed(h[:5]))))
    return z, v2, v1, e15, mbase, h[5]


def core_setup(p, five, q):
    A, B, c4, c2, c1 = five
    c3, k, ell = c3_for(p, A, B)
    c = [0, c1, c2, c3, c4, B, A, 0, 1]
    e0 = series_data(p, c)[3]
    e1 = series_data(p, add(c, [1]))[3]
    slope = e1 - e0
    assert slope
    c = add(c, [-e0 / slope])
    z, v2, v1, e, mbase, h = series_data(p, c)
    assert e == 0 and z == q*q
    quartic = [0, ell, k, 0, 1]
    return c, quartic, z, [0, v1, v2], mbase, h, slope


def tail(p, setup, q, r, readout=False):
    c, quartic, z, eta, mbase, h, _ = setup
    m = add(mbase, [r])
    w = add(scale(z, c), scale(r, quartic), eta)
    u = scale(1 / Q(q), w)
    d = add(m, u)
    n = add(p, scale(-1, mul(c, mul(m, m))), mul(c, mul(u, u)))
    cu = mul(c, u)
    s0, nrem = divide(n, d)
    s1, crem = divide(cu, d)
    assert len(n) <= 17 and not coef(s0, 3) and not coef(s1, 3)
    assert coef(crem, 11) == q * h
    e = -Q(coef(nrem, 11), 2 * coef(crem, 11))
    rem = add(nrem, scale(2 * e, crem))
    b = coef(rem, 8)
    rem = add(rem, scale(-b, c))
    if readout:
        sp = add(s0, scale(2*e, s1))
        return sp, b + e*e, add(rem, scale(-e, sp))
    return [coef(rem, i) for i in (10, 9, 7, 6, 5, 3)], e


def quadratic_test(p, setup, q):
    values = [tail(p, setup, q, Q(i))[0][:2] for i in (0, 1, -1, 2)]
    quadratics = []
    for c, plus, minus, at_two in zip(*values):
        a, b = (plus + minus)/2 - c, (plus - minus)/2
        assert at_two == 4*a + 2*b + c
        quadratics.append((a, b, c))
    (a, b, c), (aa, bb, cc) = quadratics
    h, j = a*bb - aa*b, a*cc - aa*c
    resultant = a*j*j - b*j*h + c*h*h
    return quadratics, h, j, resultant


def coordinates(p, basis):
    r = list(p)
    out = []
    for b in reversed(basis):
        v = coef(r, len(b) - 1)
        r = add(r, scale(-v, b))
        out.append(v)
    assert not r
    return list(reversed(out))


def original_parameters(c, m, u, s, beta, f):
    d, dp = add(m, u), add(m, scale(-1, u))
    A, B, C = (coef(c, i) for i in (6, 5, 3))
    a = Q(A-1, 2)
    cr = C - a*B
    br = B - cr
    ell, k = coef(d, 9)-B, coef(d, 10)-A
    delta = A*ell + B*k - C - 2*k*ell
    H6, H5, H3 = [coef(d, i) - coef(d, 8)*coef(c, i) for i in (6, 5, 3)]
    n0, o0 = H6 - B*ell + A*A*k, H5 - C*k + A*B*k
    m4 = Q(H3 - ell*n0 - k*o0 + A*k*C, delta)
    n2, o1 = n0 - (k-A)*m4, o0 - (ell-B)*m4
    E = [mono(1), mono(2), mono(4)]
    cflat = [0, 0, 0, C, 0, B, A, 0, 1]
    q8 = add(cflat, mono(4, a*(a+1)), mono(2, br*cr))
    u3 = [o1, n2 - br*cr, m4 - a*(a+1)]
    q12 = mul(add(q8, linear(u3, E)), [0, ell, k, 0, 1])
    w8 = E + [q8]
    w12 = w8 + [q12]
    without_const = lambda v: add(v, [-coef(v, 0)])
    craw, araw, draw = map(without_const, (c, dp, d))
    w = coordinates(add(araw, scale(-1, q12)), w8)
    z = coordinates(add(craw, scale(-1, q8)), E)
    t = coordinates(add(draw, scale(-1, q12)), w8)
    corr = add(scale(coef(c, 0), dp), scale(coef(dp, 0), craw), s)
    sraw = without_const(corr)
    readout = add(scale(beta, c), f, scale(coef(corr, 0), d), scale(coef(d, 0), sraw))
    return ([0, a, br, cr] + u3 + [ell, k] + w + z + coordinates(sraw, w12)
            + t + coordinates(readout, [[1]] + w12) + [coef(d, 0), 1])


def pair_test(c, m, u, beta, f):
    # On s=0, exchanging d and d' leaves the output unchanged.
    points = [original_parameters(c, m, scale(sign, u), [], beta, f) for sign in (1, -1)]
    outputs = [circ(point)[0] for point in points]
    assert points[0] != points[1] and outputs[0] == outputs[1]
    dets = []
    for point in points:
        cols = [circ(point, i)[1] for i in range(33)]
        mat = [[coef(col, j) for col in cols] for j in range(33)]
        dets.append(det_mod(mat, 101)[0])
    print("Equal-target pair, original Jacobian determinants mod 101:", dets)
    return dets


def sample():
    A, B, c3, k, ell = 2, -1, 3, -2, 1
    c = [-2, 1, 2, c3, -1, B, A, 0, 1]
    quartic = [0, ell, k, 0, 1]
    m = add(mul(c, quartic), [1, 2, -2, 1, 3, -1, 2], scale(2, c))
    q, r, e = Q(2), Q(-3), Q(3)  # e is the constant shift in U itself
    u = add(scale(q, c), scale(r / q, quartic), [e, 2, -1])
    d = add(m, u)
    s, beta, f = [1, -1, 2, 0, 3], 2, [-1, 2, 2, 0, -2]
    p = add(mul(c, mul(d, add(m, scale(-1, u)))), mul(s, d), scale(beta, c), f)
    theta = original_parameters(c, m, u, s, beta, f)
    assert circ(theta)[0] == p
    five = [A, B, c[4], c[2], c[1]]
    setup = core_setup(p, five, q)
    assert setup[0] == c
    z, _, _, ep, _, h = series_data(p, c)
    slopes = [series_data(p, add(c, [i]))[3] for i in range(4)]
    assert all(v == i * setup[-1] for i, v in enumerate(slopes))
    residual, recovered_e = tail(p, setup, q, r)
    assert not any(residual) and recovered_e == e and ep == 0
    assert tail(p, setup, q, r, readout=True) == (s, beta, f)
    cr = reverse_series(c, 8, 17)
    rho = sdiv(ssqrt(sdiv(reverse_series(p, 32, 17), cr)), cr)
    assert rho[5] == 0 and (rho[6], rho[7], rho[9]) == (2, -1, 5)
    assert series_data(p, add(c, mono(1)))[0] - z == rho[6]/h
    c_shift = add(c, [0, B-ell, A-k, 0, 1])
    shifted = reverse_series(c_shift, 8, 17)
    rho_shift = sdiv(ssqrt(sdiv(reverse_series(p, 32, 17), shifted)), shifted)
    assert rho_shift[6:8] == rho[6:8] and rho_shift[9] - rho[9] == 3*h/2
    for rr in (Q(-3), Q(0), Q(4)):
        omega = add(scale(rr, quartic), setup[3])
        dhat = add(setup[4], scale(q, c))
        _, rem1 = divide(mul(c, omega), dhat)
        _, rem2 = divide(mul(c, mul(omega, omega)), dhat)
        assert coef(rem2, 11) == 2*coef(setup[3], 2)*coef(setup[3], 1)
        assert [coef(rem1, d) for d in (10, 9)] == [coef(setup[3], d) for d in (2, 1)]
    flipped, _ = tail(p, setup, -q, r)
    assert any(flipped)
    print("Rational point: h[-1], Z, c0 slope, recovered U-shift:", h, z, setup[-1], recovered_e)
    print("Six equations:", list(map(str, residual)))
    print("Opposite q at same r, six equations:", list(map(str, flipped)))
    for sign in (q, -q):
        qs, hlin, jlin, resultant = quadratic_test(p, setup, sign)
        print("q =", str(sign), "quadratics:", [list(map(str, row)) for row in qs],
              "linear:", str(hlin), str(jlin), "scaled resultant:", str(resultant))
        assert hlin and qs[0][0] and (resultant == 0) == (sign == q)
        assert [row[0] for row in qs] == [-rho[6]/z, -rho[7]/z]
        fs = [tail(p, setup, sign, Q(i))[0] for i in range(5)]
        def top_difference(column, order):
            vals = [row[column] for row in fs]
            for _ in range(order):
                vals = [b-a for a, b in zip(vals, vals[1:])]
            return vals
        assert all(x == 0 for x in top_difference(2, 3))
        as7 = top_difference(2, 2)[0]/2
        assert as7-A*qs[1][0]-B*qs[0][0] == 2*setup[-1]/z
        assert [top_difference(j, 3)[0]/6 for j in (3, 4, 5)] == [
            (A-2*k)/(sign*z), (B-2*ell)/(sign*z), (c3-2*k*ell)/(sign*z)]
    weights = ([2, 3, 4, 5, 6, 7, 8] + [2, 3, 4, 6, 7, 8, 9, 10, 11, 12]
               + [4, 8, 10, 11, 12] + [16, 18, 19, 20, 24, 28, 30, 31, 32])
    assert Q(prod(range(2, 33)), prod(weights)) == Q(3018158325, 4096)
    assert pair_test(c, m, u, beta, f) == [90, 58]
    return p, setup, q, r


def additional_checks():
    checked = 0
    for seed in range(1, 7):
        rng = Random(seed)
        draw = lambda: rng.randint(-4, 4)
        A, B, chi, k, ell = [draw() for _ in range(5)]
        delta = A*ell + B*k - chi - 2*k*ell
        if not delta:
            continue
        c = [draw(), draw(), draw(), chi, draw(), B, A, 0, 1]
        b4 = [0, ell, k, 0, 1]
        m = add(mul(c, add(b4, [draw()])), [draw() for _ in range(7)])
        q, r, e = Q(seed+1), Q(draw()), Q(draw())
        u = add(scale(q, c), scale(r/q, b4), [e, draw(), draw()])
        s, f = (trim([draw(), draw(), draw(), 0, draw()]) for _ in range(2))
        beta = draw()
        p = add(mul(c, mul(add(m, u), add(m, scale(-1, u)))),
                mul(s, add(m, u)), scale(beta, c), f)
        slope = series_data(p, add(c, [1]))[3] - series_data(p, c)[3]
        if not slope:
            continue
        setup = core_setup(p, [A, B, c[4], c[2], c[1]], q)
        assert setup[0] == c and setup[5] == -delta
        assert tail(p, setup, q, r) == ([0]*6, e)
        assert tail(p, setup, q, r, readout=True) == (s, beta, f)
        assert circ(original_parameters(c, m, u, s, beta, f))[0] == p
        fminus, fzero, fplus, ftwo = [tail(p, setup, q, Q(v))[0] for v in (-1, 0, 1, 2)]
        quad = [(mval+pval)/2-zval for mval, zval, pval in zip(fminus, fzero, fplus)]
        assert quad[2] - A*quad[1]-B*quad[0] == 2*slope/(q*q)
        assert all(ftwo[i] - 3*fplus[i] + 3*fzero[i] - fminus[i] == 0 for i in range(3))
        checked += 1
    assert checked >= 2
    print("Additional exact reconstructions:", checked, "of six fixed small input choices")


if __name__ == "__main__":
    jacobian()
    sample()
    additional_checks()
