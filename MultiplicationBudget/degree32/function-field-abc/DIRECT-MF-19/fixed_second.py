"""Universal bounds and an exact specialization for FIXED-SECOND.md.

Run python -B fixed_second.py with python-flint 0.9.0, assertions enabled.
"""

from math import comb

from flint import fmpq, fmpq_mpoly_ctx, nmod_mpoly_ctx

from fourteen import equations
from normal import I, Jet, Q, solve, square

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")


def first_plane(rows):
    """A member of the rational NORMAL family with K1=1."""
    high = dict(zip(range(7, 15), map(Q, [8, -9, 7, -4, 6, -9, -1, 9])))
    high[16] = Q(1)
    tau = Q(-9)
    x, y, c = high[14], high[13], high[11]
    m = dict(zip(I, map(Q, [1, 5, -2, -1, 0, 3, 7, 9, 0, -4, 3])))

    def chart(src):
        q, d, f, j, u, v, g4, n1, n2, r, s, *z = src
        K, a, b = q * q, x - d, y - f
        g = c - a * f - b * d
        S = {**dict(enumerate(z)), **high}
        N = {12: q, 10: q*d, 9: q*f, 8: j, 7: q*g, 6: u, 5: v, 4: g4, 2: n2, 1: n1}
        h = {}
        for i in range(8, -1, -1):
            h[i] = (square(N, i+16) - 2*sum(h[l]*high.get(i+16-l, 0) for l in h))/2
        N[3] = (2*sum(h[l]*high.get(15-l, 0) for l in h) - tau - square(N, 15))/(2*q)
        h[0] -= K*K/8
        mu = S[12] - a*d
        ha, hb = S[10] - b*f - d*mu, S[9] - a*g - f*mu
        hc = S[7] - g*mu - a*hb - b*ha
        A, B = x - 2*a, y - 2*b
        C = g - a*B - b*A
        U, W = (u - q*ha - j*A)/q, (v - q*hb - j*B)/q
        l = (N[3] - q*hc - j*C)/q
        ratio = (l - (y-3*b)*U - (x-3*a)*W)/(2*U*W)
        D = {8: Q(1), 6: A + U*ratio, 5: B + W*ratio, 3: C + l*ratio}
        T = {i: (N[i] - j*D.get(i, 0))/q for i in (12, 10, 9, 8, 7, 6, 5, 3)}
        R = {i: (2*sum(h[l]*S.get(i-l, 0) for l in h) + square(h, i)
                 - square(N, i) + r*T.get(i, 0) + s*D.get(i, 0)) for i in I}
        return R, D, T, N, (K, U, W, mu - j/q, g4/q, b, a)

    src = list(map(Q, [1, -2, 9, -1, 7, 9, 7] + [0]*11))
    _, D, T, N, theta = chart(src)
    assert theta == (1, -118, -1105, 14, 7, -10, 11)
    for i, flag in ((8, D), (12, T)):
        m[i] = -sum(q*m[j] for j, q in flag.items() if j != i)
    for j in (1, 2):
        src[9-j] = -sum(q*m.get(j+i, 0) for i, q in N.items())

    def grad(v):
        jets = [Jet(y, tuple(Q(i == j) for j in range(18))) for i, y in enumerate(v)]
        R = chart(jets)[0]
        cov = sum(m[i]*R[i] for i in I).grad
        assert not any(cov[7:11])
        return cov

    g0 = grad(src)

    def column(j):
        moved = src.copy()
        moved[j] += 1
        return [a-b for a, b in zip(grad(moved)[:7], g0[:7])]

    mat = list(zip(*(column(j) for j in range(9, 16))))

    def point(u, v):
        V = src.copy()
        V[16], V[17] = Q(v), Q(u)
        V[9:16] = solve(mat, [-x for x in grad(V)[:7]])[0]
        assert not any(grad(V)[:7]) and grad(V)[11:] == g0[11:]
        R = chart(V)[0]
        R[15] = tau
        S = {**high, **dict(enumerate(V[11:]))}
        labels = [S[i] for i in range(15)] + [R.get(i, Q(0)) for i in range(3, 16)]
        vals = [fmpq(str(q)) for q in [*theta, *labels]]
        vals += [0]*(len(rows[0].context().gens()) - len(vals))
        assert all(not row(*vals) for row in rows)
        return labels

    return theta, [point(*uv) for uv in [(0, 0), (1, 0), (0, 1)]]


# First 35 variables are FOURTEEN data with B replaced by R. Indices 35..39
# and 40..49 are independent slopes of S0..4 and R3..12. Index 51 is t.
univ = fmpq_mpoly_ctx.get(tuple(f'w{i}' for i in range(52)))


def form(row, axis, lo, hi):
    """Multiply by t^hi (1-t)^(-lo) after K=(1-t)/t, B=R/K.
    With axis 6 or 5, first take the directional derivative along u or v.
    """
    out = {}
    for mm, q in row.to_dict().items():
        m = list(map(int, mm[:35]))
        assert not any(mm[35:])
        e = m[0] - sum(m[22:35])
        assert lo <= e <= hi
        m[0] = 0
        if axis is None:
            entries = [(m+[0]*17, 1)]
        else:
            entries = []
            for r in [*range(7, 12), 7+axis, 27+axis, *range(22, 32)]:
                if not m[r]:
                    continue
                n = m+[0]*17
                n[r] -= 1
                if r < 12:
                    n[r+28] += 1
                elif r in range(22, 32):
                    n[r+18] += 1
                entries.append((n, m[r]))
        for n, mult in entries:
            for j in range(e-lo+1):
                n[51] = hi-e+j
                key = tuple(n)
                out[key] = out.get(key, 0) + q*((-1)**j)*comb(e-lo, j)*mult
    return univ.from_dict(out)


def weight(f, weights, t_weight=1):
    return max((sum(int(i)*j for i, j in zip(m, weights)) + int(m[51])*t_weight
                for m in f.to_dict()), default=-100)


def universal(rows):
    t = univ.gens()[51]
    U, W = univ.gens()[1:3]
    h = [form(r, None, -1, 1) for r in rows[:4]]
    u = [form(r, 6, -1, 1) for r in rows[:4]]
    v = [form(r, 5, -1, 1) for r in rows[:4]]
    au = form(rows[4]+rows[5], 6, -2, 2)
    bu = form(rows[4], 6, -2, 2)
    av = form(rows[4], 5, -2, 2)/(-2*t**2)
    bv = form(rows[5], 5, -2, 1)
    at0 = lambda f: f.subs({'w51': 0})
    at1 = lambda f: f.subs({'w51': 1})
    # Independent c and G columns, degrees in U or W as used below.
    for j, (A, B, dh) in enumerate([(au, bu, v), (av, bv, u)], 1):
        assert A.degrees()[j] == 2 and not A.derivative(4)
        assert B.degrees()[j] <= 2 and B.degrees()[4] == 1
        assert B.derivative(4).degrees()[j] == 0
        assert not h[0].derivative(4)
        assert [r.degrees()[j] for r in h] == ([1, 2, 2, 2] if j == 1 else [1, 2, 1, 1])
        assert [r.degrees()[j] for r in dh] == [0, 0, 0, 1]
        assert all(not r.derivative(4) and not at0(r) for r in dh)
        assert all(not at0(r.derivative(4)) for r in h)
    assert not at0(au/t) and at0(bu/t) == W/2 and at0(bv) == U/2
    assert not at1(bv) and not at1(au.derivative(1).derivative(1))
    assert not at1(bu.derivative(1).derivative(1))
    assert all(not at1(f.derivative(4)) for f in [bu, h[1], h[2]])
    assert not at1(h[0].derivative(1))
    assert av.derivative(2).derivative(2) == 2*(1-t)
    # Axis v. The four pivot solutions have t-degrees at most 1,2,3,5.
    wv = [0, 5, 6, 3, 0, 2, 1]
    vals = list(univ.gens())
    for i, j in enumerate([6, 5, 3, 1]):
        f = v[i]/t
        assert weight(f, wv) <= wv[j] and f.derivative(j) == (-1 if i == 3 else 1)
        vals[j] -= f.compose(*vals)/f.derivative(j)
    assert not at0(vals[1])
    # Axis u. Track pole orders at P=0 separately from growth at infinity.
    pole = [0, 3, 2, 2, 4, 0, 1]
    wu = [0, 2, 3, 1, 0, 1, 0]
    vals = list(univ.gens())
    vals[5] -= u[0]/t
    Prow = (u[2]/t).compose(*vals)
    assert Prow.degrees()[6] == 1 and Prow.degrees()[51] <= 2
    assert u[0].derivative(5) == u[1].derivative(3) == -u[3].derivative(2) == t
    for i, j in [(0, 5), (1, 3), (3, 2)]:
        assert weight(u[i]/t, wu) <= wu[j] and weight(u[i]/t, pole, 0) <= pole[j]
    a0, x = vals[6], vals[21]
    vals[3] -= at0((u[1]/t).compose(*vals))
    assert at0((u[3]/t).compose(*vals)) + W == (x-4*a0)*at0(Prow)
    for A, B, dh, w, limits in [
        (av, bv, u, wv, [13, 14, 7, 13, 14, 7, 3, 4]),
        (au, bu, v, wu, [9, 9, 6, 7, 8, 4, 2, 2]),
    ]:
        pieces = [A, B, B.derivative(4), h[0], h[1], h[1].derivative(4), dh[0], dh[1]]
        assert [weight(f, w) for f in pieces] == limits
    assert [weight(f, pole, 0) for f in [au, bu, *h]] == [6, 6, 5, 7, 6, 7]
    assert [weight(f, pole, 0)+4 for f in v] == [5, 5, 6, 7]
    # Equal K. All slopes and row bounds before eliminating a and W.
    half = lambda f: f.subs({'w51': fmpq(1, 2)})
    low = [half(form(r, i, -2, 2))*16 for r in rows[4:6] for i in (6, 5)]
    assert [r.derivative(4) for r in low] == [-4*W, 0, 4*W, -4*U]
    assert [weight(f, pole, 0) for f in low] == [6, 5, 6, 7]
    assert [weight(f, pole, 0) for f in u] == [0, 2, 1, 2]
    assert [weight(f, pole, 0) for f in [*h, *v]] == [5, 7, 6, 7, 1, 1, 2, 3]
    pos = [0, 6, 7, 4, 8, 3, 2]
    assert [weight(f, pos, 0) for f in low] == [15, 14, 15, 14]
    assert [weight(f, pos, 0) for f in [*h, *u, *v]] == [13, 14, 15, 17, 3, 4, 5, 7, 2, 3, 4, 6]
    # Keep the two slope vectors independent in the oblique calculation.
    args = list(univ.gens())
    delta = args[0]
    # The actual slopes do not read any S0..6, R3..14. Give v its own
    # symbols also for the remaining possible coincidences among the labels.
    args[35:40] = list(univ.gens()[7:12])
    args[40:50] = list(univ.gens()[22:32])
    all_slopes = [*u, *v, au, bu, av, bv]
    assert all(not f.derivative(i) for f in all_slopes
               for i in [*range(7,14), *range(22,34)])
    vector = [4*(half(r)+t*half(s).compose(*args)) for r, s in zip(u, v)]
    values = list(univ.gens())
    values[6] += delta
    values[5] -= delta*t
    diff = lambda r: r.compose(*values) - r
    assert not diff(vector[0]) and vector[1].derivative(3) == 2
    values[3] -= diff(vector[1])/2
    reduced = diff(vector[2])/delta
    assert reduced.derivative(0) == 2*t and reduced.degrees()[51] == 3
    assert vector[3].derivative(2) == -2 and vector[3].derivative(1) == -2*t
    assert rows[0].derivative(1) == 2*rows[0].context().gens()[2]
    assert rows[1].derivative(4) == 2*rows[0].context().gens()[1]
    assert rows[2].derivative(4) == 2*rows[0].context().gens()[2]
    for r in [*h, *low]:
        assert max(int(m[1]+m[2]) for m in r.to_dict()) <= 2
    print("Universal row, pivot, endpoint and weight checks passed.")


# Work over the residue field only after the universal bounds have been checked.
prime = 65521
ctx = nmod_mpoly_ctx.get(('W', 'G', 'U', 'L', 'a', 'b', 't', 'z', 'c'), prime)
W, G, U, L, a, b, t, z, c = ctx.gens()
one = ctx.constant(1)
zero = ctx.constant(0)


def mod(q):
    return int(q.numerator) * pow(int(q.denominator), -1, prime) % prime


def specialize(rows, planes, u, v, same=False):
    values = [one, U, W, L, G, b, a]
    for q, r, s in zip(*planes):
        values.append(mod(q)*one + mod(r-q)*u + mod(s-q)*v)

    def expand(i, f):
        out = zero
        for mm, q in f.to_dict().items():
            m = list(map(int, mm[:35]))
            e = m[0] - sum(m[22:])
            term = mod(q)*one
            if not same:
                lo, hi = ((-1, 1) if i < 4 else (-2, 2))
                term *= (1-t)**(e-lo)*t**(hi-e)
            for j, d in enumerate(m):
                if j and d:
                    term *= values[j]**d
            out += term
        return out

    return [expand(i, f) for i, f in enumerate(rows)]


def det(r, s, v):
    """Coefficient determinant in G,c,1."""
    def split(f):
        x, y, h = f.derivative(1), f.derivative(8), f.subs({'G': 0, 'c': 0})
        assert f == x*G + y*c + h
        return x, y, h

    x, y, w = map(split, (r, s, v))
    return ((x[0]*y[1]-y[0]*x[1])*w[2] + (y[0]*w[1]-w[0]*y[1])*x[2]
            + (w[0]*x[1]-x[0]*w[1])*y[2])


def subst(f, values):
    return f.compose(*values)


def axes(rows, planes, theta, vertical):
    data = specialize(rows, planes, c, z) if vertical else specialize(rows, planes, z, c)
    slopes = [f.derivative(7) for f in data]
    val = list(ctx.gens())
    if vertical:
        for i, j in enumerate([4, 5, 3, 2]):
            f = subst(slopes[i], val)
            val[j] -= f/f.derivative(j)
        assert not val[2].subs({'t': 0})
        H = [subst(r.subs({'z': 0}), val) for r in data[:4]]
        A = subst(slopes[4], val)/(-2*t**2)
        B = subst(slopes[5], val)/t
        var, degrees, top, index = 0, [2, 2], 50, [1, 3]
        diagonal = mod(theta[2])
    else:
        val[5] -= slopes[0]/t
        f = subst(slopes[2], val)/t
        P = f.derivative(4)
        val[4] = -f.subs({'a': 0})
        assert P.degrees()[6] == 2 and P.gcd(val[4]) == 1
        assert all(P.subs({'t': q}) for q in (0, 1, pow(2, -1, prime)))
        poles = [2, 4, 3, 2, 1, 0, 0, 0, 4]

        def clear(f, order):
            # val holds numerators of a,L,W. U,G,c now denote rescaled variables.
            out = zero
            for mm, r in f.to_dict().items():
                exps = list(map(int, mm))
                h = order-sum(x*y for x, y in zip(poles, exps))
                assert h >= 0
                term = int(r)*P**h
                for x, d in zip(val, exps):
                    if d:
                        term *= x**d
                out += term
            return out

        val[3] -= clear(slopes[1]/t, 2)
        val[0] += clear(slopes[3]/t, 2)
        assert not val[0].subs({'t': 0})
        H = [clear(f.subs({'z': 0}), n) for f, n in zip(data[:4], (5, 7, 6, 7))]
        A = clear(slopes[4]+slopes[5], 6)
        B = clear(slopes[4], 6)
        var, degrees, top, index = 2, [3, 2, 2], 87, [1, 2, 3]
        p0 = P.subs({'t': pow(2, -1, prime)})
        diagonal = mod(theta[1])*int(p0.leading_coefficient())**3 % prime
    assert A.degrees()[var] == 2
    d0 = A.subs({'t': pow(2, -1, prime)})
    assert not d0.subs({('W' if vertical else 'U'): diagonal})
    assert d0.derivative(var).subs({('W' if vertical else 'U'): diagonal})
    ds = [det(B, H[0], H[i]) for i in index]
    assert [d.degrees()[var] for d in ds] == degrees
    res = [A.resultant(d, var) for d in ds]
    assert res[0].degrees()[6] == top
    g = zero
    for r in res:
        g = g.gcd(r)
    forced = (t**6*(1-t)**2 if vertical else t**12*(1-t))*(1-2*t)**2
    assert g == forced/forced.leading_coefficient()
    print('v' if vertical else 'u', 'degrees', [q.degrees()[6] for q in res],
          'gcd degree', g.degrees()[6])


def equal_slope(rows, planes, theta):
    _, U1, W1, _, _, b1, a1 = map(mod, theta)
    data = specialize(rows, planes, z, c+t*z, same=True)
    val = list(ctx.gens())
    val[5] = b1*one-t*(a-a1)
    val[3] -= subst(data[1], val).derivative(7)/2
    f = subst(data[2], val).derivative(7)/(a-a1)
    assert f.derivative(4) == 2*t
    val[0] += subst(data[3], val).derivative(7)/2
    H = [subst(h, val).subs({'z': 0}) for h in data[:4]]
    low = [subst(h, val).derivative(7) for h in data[4:]]
    J = [low[0]+low[1]+2*t*H[1], low[0]+2*H[2]]
    assert all(not j.derivative(1) for j in J)
    # The swapped branch with a=a1.
    swap = []
    for j in J:
        r = zero
        for mm, q in j.subs({'a': a1}).to_dict().items():
            m = list(map(int, mm))
            assert not any(m[k] for k in (0, 1, 3, 4, 5, 7, 8))
            r += int(q)*W1**m[2]*t**(2+m[6]-m[2])
        swap.append(r)
    assert swap[0].degrees()[6] == 5 and swap[0].gcd(swap[1]) == t-(W1*pow(U1,-1,prime)%prime)
    N = -f.subs({'a': 0})/2
    C = N-t*a1
    assert C.degrees()[6] == 3 and C.subs({'t': 0}) and C.gcd(C.derivative(6)) == 1

    def clear(h, order):
        out = zero
        for mm, q in h.to_dict().items():
            m = list(map(int, mm))
            assert not any(m[j] for j in (0, 1, 3, 5, 7, 8))
            out += int(q)*U**m[2]*N**m[4]*t**(order+m[6]-m[4])
        return out

    A, B = [clear((H[0].derivative(8)*j-j.derivative(8)*H[0])/(a-a1), 6) for j in J]
    D = clear(det(H[0], H[1], H[3]), 11)
    assert [q.degrees()[2] for q in (A, B, D)] == [2, 2, 4]
    R, S = [A.resultant(q, 2) for q in (B, D)]
    g = R.gcd(S)
    assert R.degrees()[6] == 60
    assert g == t**12*C/C.leading_coefficient()
    print("equal K: swap degrees", [q.degrees()[6] for q in swap],
          "resultant degrees", R.degrees()[6], S.degrees()[6], "gcd degree", g.degrees()[6])


if __name__ == '__main__':
    rows = equations()[0][:6]
    universal(rows)
    theta, planes = first_plane(rows)
    axes(rows, planes, theta, True)
    axes(rows, planes, theta, False)
    equal_slope(rows, planes, theta)
