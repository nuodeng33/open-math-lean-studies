"""Upper bound for the slot 14 projection via two different partial projections."""

import itertools
from fractions import Fraction as Q
from math import comb

from flint import nmod_mat
from flint import nmod_poly as Poly

import four as f

X = f.XX
one = f.ONE
p = f.p


def line(s):
    previous = f.r
    try:
        f.r = s
        xs, data, pairs = zip(
            *(v for i in range(1, 65) if (v := f.cross_section(i))), strict=True
        )
    finally:
        f.r = previous
    U, V, S, num, _h, chi, delta = [
        f.fit(xs, ys, n)
        for ys, n in zip(zip(*data, strict=True), (2, 3, 5, 9, 1, 1, 16), strict=True)
    ]
    K = U**2 * S
    pairs2 = {}
    for i, bounds in (
        (8, ((56, 43, 30, 17), (56, 43, 30, 17))),
        (14, ((42, 29, 16), (57, 44, 31, 18))),
    ):
        pairs2[i] = [
            [
                f.fit(xs, ys, n)
                for ys, n in zip(
                    zip(*(t[i][j] for t in pairs), strict=True), limits, strict=True
                )
            ]
            for j, limits in enumerate(bounds)
        ]
    a, b = pairs2[8]
    A, B = pairs2[14]
    if s == 3:
        P = f.resultant(a, b) // delta**2
        P = P / P.leading_coefficient()
        z = f.recover(a, b, P)
        v = f.eval_mod(
            [
                f.fit(xs, ys, n)
                for ys, n in zip(
                    zip(*(t[6][0] for t in pairs), strict=True),
                    (56, 43, 30, 17),
                    strict=True,
                )
            ],
            z,
            P,
        )
        t = (f.Y[6] + f.A * v * f.mod_inv(X * K**3 * delta, P)) % P
        M = nmod_mat(
            [
                [int(u[j]) for j in range(187)]
                for u in (t.left_shift(i) % P for i in range(187))
            ],
            p,
        )
        f.simple(M.charpoly())
        print("Y6 separates the 187 lifts at r=3.")
    C = [u - X * K * v for u, v in zip(a, A + [one * 0], strict=True)]
    D = [u - chi * K * v for u, v in zip(b, A + [one * 0], strict=True)]

    def el(m, n):
        g, e = divmod(f.resultant(m, n), delta**2)
        assert not e
        return g

    assert delta.degree() == 16
    return U, V, S, num, delta, el(a, b), el(A, B), el(C, D)


def data2():
    xs = list(range(1, 100))
    vals = [line(i) for i in xs]
    limits = (2, 3, 5, 9, 16, 187, 130, 187)
    return [
        [
            f.fit(xs, [int(t[j][i]) for t in vals], (degree - i) // 2)
            for i in range(degree + 1)
        ]
        for j, degree in enumerate(limits)
    ]


def ev(v, s):
    return Poly([int(a(s)) for a in v], p)


def resultant(a, b, n):
    vals = []
    for j in range(1, n + 5):
        A, B = ev(a, j), ev(b, j)
        assert A.degree() == len(a) - 1 and B.degree() == len(b) - 1
        vals.append(int(A.resultant(B)))
    return f.fit(list(range(1, n + 5)), vals, n)


def sf(A):
    return [(v.degree(), e) for v, e in A.factor_squarefree()[1]]


def check(data):
    _U, _V, _S, _N, _D, F, G, H = data
    print(
        "degrees",
        [(len(t) - 1, max(z.degree() for z in t), t[-1].degree()) for t in data],
    )
    C = resultant(F, G, 12155)
    print("C", C.degree(), sf(C), flush=True)
    B = resultant(F, H, 17485)
    e = C.gcd(C.derivative())
    m = C // e
    m = m // m.gcd(e)
    m = m // m.gcd(B)
    assert m.degree() == 4272
    print("simple off", m.degree(), flush=True)
    return m.degree()


def wt(data, mode, K, delta):
    # x y r c auxiliary weights
    x, y, r, c = mode
    n = f.NEG
    D = (c, y, r, x, 0, x, 0, n, 0)
    L = (n, x, 0, n, 0)
    T = [0, n]
    for i in range(2, 18):
        T.append(max(D[8 - j] + T[i - j] for j in range(2, min(i, 8) + 1)))
    M = T[12::-1]
    times = f.times
    su = f.maximum
    at = f.get
    N = su(D, (n, T[15], T[14]))
    P = su(M, N)
    DN = times(D, N)
    DL = times(D, L)
    P1 = su((0,), L)
    z0 = times(D, su(times(M, M), times(N, N)))
    z1 = times(D, su(M, times(N, L)))
    z2 = times(D, su((0,), times(L, L)))

    def row(i):
        return [
            (at(P, i),),
            *((at(P, i - j), at(P1, i - j)) for j in (1, 2, 4)),
            (DN[i], max(at(P, i), at(DL, i)) if i <= 8 and i != 7 else n),
            (max(0, z0[i]), z1[i], z2[i]),
        ]

    def com(i, j, w, b):
        return [
            tuple(max(w + u, b + v) for u, v in zip(l, k, strict=True))
            for l, k in zip(row(i), row(j), strict=True)
        ]

    m = [row(i) for i in f.J5]

    def bound(R):
        return f.det_bounds(m + [R])

    a, b, g, h = [
        bound(z) for z in (com(5, 8, 0, x), com(3, 8, 0, x), row(14), com(3, 5, x, x))
    ]

    def res(u, v):
        return f.det_bounds([[(z,) for z in rr] for rr in f.sylvester(u, v, n)])[0]

    return 13 * K + res(a, b) - 2 * (delta - K), 9 * K + res(g, h) - 2 * (delta - K)


def shift(V, A):
    # x-indexed polynomial, coefficients in r, substitute r=t-A(x).
    out = [one * 0] * (max(u.degree() for u in V) + 1)
    for i, u in enumerate(V):
        for j, v in enumerate(u):
            if v:
                for k in range(j + 1):
                    out[k] += (-A) ** (j - k) * int(v) * comb(j, k) * X**i
    return out


def weight(a, x, t):
    return max(i * t + v.degree() * x for i, v in enumerate(a) if v)


def bounds(data):
    U, _V, S, _num, D, _F, _G, _H = data
    A = Poly([int(v[0]) for v in U], p) / U[0][1]
    assert shift(U, A)[0] == 0
    sm, dm = shift(S, A), shift(D, A)
    degrees = []
    for mode, t in [
        ((1, 3, 2, 4), 0),
        ((3, 7, 6, 8), 2),
        ((1, 2, 2, 2), 1),
        ((1, 1, 2, 2), 2),
        ((0, 0, 1, 1), 1),
    ]:
        x = mode[0]
        s = weight(sm, x, t)
        assert s == max(3 * x + t, 2 * t + x)
        dd = weight(dm, x, t)
        v = wt(data, mode, s + 2 * t, dd)
        assert (s, dd, v) == [
            (3, 12, (135, 94)),
            (11, 38, (419, 296)),
            (4, 13, (148, 103)),
            (5, 16, (187, 130)),
            (2, 6, (78, 54)),
        ][len(degrees)]
        print("weights", mode, t, s, dd, v)
        degrees.append((x, t, *v))

    def profile(j):
        return [
            min((v[j] - i * v[1]) // v[0] for v in degrees if v[0])
            for i in range(degrees[-1][j] + 1)
        ]

    def concave(v):
        h = []
        for i, a in enumerate(v):
            while len(h) > 1 and Q(a - h[-1][1], i - h[-1][0]) >= Q(
                h[-1][1] - h[-2][1], h[-1][0] - h[-2][0]
            ):
                h.pop()
            h.append((i, a))
        return h

    a, b = profile(2), profile(3)
    h = concave(a)
    degree = a[-1] * (len(b) - 1) + sum(
        max(z * (j - i) + (m - n) * k for k, z in enumerate(b))
        for (i, m), (j, n) in itertools.pairwise(h)
    )
    print("hulls", h, concave(b), "upper", degree)
    assert degree == 10620
    return degree


def basepts(data):
    U, V, S, N, D, _F, _G, _H = data
    A = Poly([int(v[0]) for v in U], p) / U[0][1]
    v = shift(V, A)[0]
    assert v.degree() == 3
    f.simple(v)
    f.coprime(shift(D, A)[3], v)
    f.coprime(shift(S, A)[1], v)

    def res(a, b):
        # Interpolate from points where the nominal x degrees hold.
        while not b[-1]:
            b = b[:-1]
        m = len(a) - 1
        n = len(b) - 1
        lim = n * max(z.degree() for z in a) + m * max(z.degree() for z in b)
        xs = []
        ys = []
        for i in range(1, lim + 40):
            u, w = ev(a, i), ev(b, i)
            if u.degree() != m or w.degree() != n:
                continue
            xs.append(i)
            ys.append(int(u.resultant(w)))
        return f.fit(xs, ys, lim)

    sn = res(S, N)
    rep = sn.gcd(sn.derivative())
    simple = sn // rep
    simple = simple // simple.gcd(rep)
    assert simple.degree() == 14
    f.coprime(simple, res(S, U))
    f.coprime(simple, res(S, [t.derivative() for t in D]))
    f.coprime(simple, res(S, [t.derivative() for t in S]))
    print("ordinary centres", v.degree(), simple.degree())
    return 39 * 27 * v.degree() + 13 * 9 * simple.degree()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert f.isprime(p)
    samples = data2()
    upper = bounds(samples)
    base = basepts(samples)
    off = check(samples)
    assert upper - base - off == 1551
    print("maximum remaining", upper - base - off)
