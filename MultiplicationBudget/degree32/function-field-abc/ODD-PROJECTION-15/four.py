"""FOUR.md. Max-plus bounds, then independent exact modular witnesses.

The bounds hold before specialization. All interpolations below use those
bounds, not degrees inferred from samples. No data from another script.
"""

from functools import cache
from itertools import permutations
from math import inf

from flint import nmod_mat
from flint import nmod_poly as Poly
from sympy import isprime

if not __debug__:
    raise RuntimeError("Keep assertions on")


J5 = (16, 13, 11, 9, 7)
ODD_FLAGS = (6, 8)
EVEN_FLAGS = (10, 12, 14)
FLAGS = ODD_FLAGS + EVEN_FLAGS
NEG = -inf


# Each coefficient of m^j has an integer weight upper bound or is zero.
# The same max-plus convolution is used for X-polynomials and m-polynomials.
def get(v, j, missing=NEG):
    return v[j] if 0 <= j < len(v) else missing


def maximum(*seqs):
    return tuple(max(get(v, j) for v in seqs) for j in range(max(map(len, seqs))))


def times(u, v):
    return tuple(
        max(w + get(v, i - j) for j, w in enumerate(u))
        for i in range(len(u) + len(v) - 1)
    )


def det_bounds(mat):
    bound = ()
    for cols in permutations(range(len(mat))):
        term = (0,)
        for row, col in zip(mat, cols, strict=True):
            term = times(term, row[col])
        bound = maximum(bound, term)
    return tuple(bound[: max(i + 1 for i, t in enumerate(bound) if t != NEG)])


def matrix_bounds(weights, low_only=False, qweight=0):
    """The last column is either the full RHS or just its low-data variation."""
    x, y, c = weights
    # D,L,M,N,P indexed by increasing powers of X, with m=0.
    D = (c, y, 0, x, 0, x, 0, NEG, 0)
    L = (NEG, x, 0, NEG, 0)
    T = [0, NEG]
    for i in range(2, 18):
        T.append(max(D[8 - j] + T[i - j] for j in range(2, min(i, 8) + 1)))
    M = T[12::-1]
    N = maximum(tuple(a + qweight for a in D), (NEG, T[15] - qweight, T[14] - qweight))
    P = maximum(M, N)
    DN = times(D, N)
    DL = times(D, L)
    # P_m=P+m(1+L/q)
    Lq = tuple(a - qweight for a in L)
    P1 = maximum((0,), Lq)
    z0 = times(D, maximum(times(M, M), times(N, N)))
    z1 = times(D, maximum(M, times(N, Lq)))
    z2 = times(D, maximum((0,), times(Lq, Lq)))

    def row(i):
        assert i not in (0, 1, 2, 4)
        # Last modified column has slope 2(P-DL)/q. Its quadratic term is in E.
        slope = max(get(P, i), get(DL, i)) - qweight if i <= 8 and i != 7 else NEG
        rhs = (0,) if low_only else (max(0, z0[i]), z1[i], z2[i])
        return [
            (get(P, i),),
            *((get(P, i - j), get(P1, i - j)) for j in (1, 2, 4)),
            (DN[i], slope),
            rhs,
        ]

    def mix(*items):
        # items are (scalar weight,row) pairs
        return [
            maximum(*(tuple(weight + t for t in R[j]) for weight, R in items))
            for j in range(6)
        ]

    B = [row(i) for i in J5]
    M5 = det_bounds([R[:5] for R in B])
    w = mix(*((0, row(i)) for i in FLAGS))
    tail = [
        mix((0, row(5)), (x, w)),
        mix((0, row(3)), (x, w)),
        mix(*((0, row(i)) for i in EVEN_FLAGS)),
        row(14),
        mix((x, row(3)), (x, row(5))),
    ]
    return [M5] + [det_bounds(B + [R]) for R in tail]


def sylvester(a, b, missing):
    m, n = len(a) - 1, len(b) - 1
    return [
        [missing] * j + list(v[::-1]) + [missing] * (k - j - 1)
        for v, k in ((a, n), (b, m))
        for j in range(k)
    ]


def verify_bounds():
    modes = ((1, 1, 2), (0, 1, 1), (0, 0, 1))
    full = [matrix_bounds(w) for w in modes]
    low = [matrix_bounds(w, True) for w in modes]
    assert full == [
        [
            (7,),
            (20, 16, 12, 8),
            (20, 16, 12, 8),
            (17, 13, 9),
            (15, 11, 7),
            (21, 17, 13, 9),
        ],
        [(2,), (8, 6, 4, 2), (8, 6, 4, 2), (7, 5, 3), (6, 4, 2), (8, 6, 4, 2)],
        [(1,), (4, 3, 2, 1), (4, 3, 2, 1), (3, 2, 1), (3, 2, 1), (4, 3, 2, 1)],
    ]
    lengths = (1, 4, 4, 3, 3, 4)
    # Explicit factors U^extra * K^(ell-i), ell = degree in m + 1.
    extras = (0, 0, 0, 1, 0, 0)
    degs = []
    for j, (ell, extra) in enumerate(zip(lengths, extras, strict=True)):
        for i in range(ell):
            assert full[1][j][i] <= 2 * (ell - i) + extra
            assert full[2][j][i] <= ell - i
        if j:
            for a, b in zip(full, low, strict=True):
                assert all(t < a[j][i] for i, t in enumerate(b[j]))
        degs.append(
            tuple(t + 9 * (ell - i) + 2 * extra for i, t in enumerate(full[0][j]))
        )
    assert degs == [
        (16,),
        (56, 43, 30, 17),
        (56, 43, 30, 17),
        (46, 33, 20),
        (42, 29, 16),
        (57, 44, 31, 18),
    ]
    for j, k, length in ((1, 2, 187), (3, 5, 142), (4, 5, 130)):
        M = sylvester(degs[j], degs[k], NEG)
        top = det_bounds([[(a,) for a in row] for row in M])[0]
        assert top == length + 32
    print("Raw weights", *full, sep="\n")
    print("Low-input variations", *low, sep="\n")
    print("Cleared x-degrees", degs)
    print("Sylvester bounds 219,174,162")
    # At h(x)=0, c has q-degree at most 2, and q^2 enters T at step 8.
    assert matrix_bounds((0, 0, 2), qweight=1)[:3] == [
        (2,),
        (8, 5, 2, -1),
        (8, 5, 2, -1),
    ]
    assert matrix_bounds((0, 0, 2), True, qweight=1)[:3] == [(2,), (4, 1), (4, 1)]


# One simultaneous specialization over a prime field. Parameter x is kept
# symbolic by bounded-degree interpolation. Y is indexed by ordinary X-degree.
p = 1000003
A, d, r, q = 1, 2, 3, 4
Y = [i * i + 1 if i not in (0, 1, 2, 4) else 0 for i in range(31)] + [0, 1]
half = pow(2, -1, p)
qi = pow(q, -1, p)
ONE = Poly([1], p)
XX = Poly([0, 1], p)


def reduced(v, modulus):
    return v % p if isinstance(modulus, int) else v * ONE % modulus


def conv(a, b, modulus=p):
    return [
        reduced(sum(u * get(b, i - j, 0) for j, u in enumerate(a)), modulus)
        for i in range(len(a) + len(b) - 1)
    ]


def high(x, y, c, modulus=p, q=q):
    k = (Y[30] - 3 * A) * half % p
    ell = reduced((Y[29] - 3 * x) * half, modulus)
    chi = (
        (5 * A * x - A * Y[29] - x * Y[30]) * half
        + Y[27] * pow(3, -1, p)
        - Y[30] * Y[29] * pow(6, -1, p)
    )
    chi = reduced(chi, modulus)
    D = [c, y, r, chi, d, x, A, 0, 1]
    L = [0, ell, k, 0, 1]
    Drev = D[::-1]
    D3 = conv(conv(Drev, Drev, modulus), Drev, modulus)
    # Recursively solve T^2 D = Y + q^2 D^3.
    T = [1]
    T2 = [1]
    for i in range(1, 18):
        w = (
            Y[32 - i]
            + q * q * get(D3, i - 8, 0)
            - sum(Drev[j] * T2[i - j] for j in range(1, min(i, 8) + 1))
        )
        w = reduced(w, modulus)
        T.append(
            reduced((w - sum(T[j] * T[i - j] for j in range(1, i))) * half, modulus)
        )
        T2.append(w)
    assert not reduced(T[5] - chi - A * T[3] - x * T[2] + 2 * A * x, modulus)
    return D, L, T, T[13], reduced(T[17] + k * T[15] + ell * T[14], modulus)


def det(mat):
    return int(nmod_mat(mat, p).det())


def subrow(a, b, v):
    return [(u - v * w) % p for u, w in zip(a, b, strict=True)]


def determinants(x, D, L, T, m, q=q):
    """Return five pairs of augmented determinants directly at one (x,m)."""
    qi = pow(q, -1, p)
    M = T[12::-1]
    M[0] = (M[0] + m) % p
    N = [q * u % p for u in D]
    N[4] = (N[4] + m * qi) % p
    N[2] = (N[2] + (m * L[2] - T[14]) * qi) % p
    N[1] = (N[1] + (m * L[1] - T[15]) * qi) % p
    P = [(v + get(N, j, 0)) % p for j, v in enumerate(M)]
    DN = conv(D, N)
    base = conv(D, conv(P, subrow(M, N + [0] * 4, 1)))
    assert all(base[i] == Y[i] for i in [15, *range(17, 33)])

    def row(i):
        return [get(P, i - j, 0) for j in (0, 1, 2, 4)] + [
            (-2 * DN[i] + 2 * m * qi * get(P, i, 0)) % p,
            (Y[i] - base[i]) % p,
        ]

    B = [row(i) for i in J5]
    M5 = [u[:5] for u in B]
    delta = det(M5)
    hrows = {}
    for i in ODD_FLAGS:
        e = pow(D[i], -1, p)
        hrows[i] = (subrow(row(5), row(i), x * e), subrow(row(3), row(i), D[3] * e))
    v = subrow([(a * x) % p for a in row(3)], row(5), D[3])
    for i in EVEN_FLAGS:
        hrows[i] = (row(i), v)
    pairs = {i: (det(B + [u]), det(B + [v])) for i, (u, v) in hrows.items()}

    if delta:
        # Verify original circuit output and determinant signs independently.
        sol = nmod_mat(M5, p).solve(nmod_mat([[u[5]] for u in B], p))
        sol = [int(sol[j, 0]) for j in range(5)]
        v0, v1, v2, v4, a = sol
        V = [(v0 + 2 * m * a * qi) % p, v1, v2, 0, v4]
        N[0] = (N[0] + a) % p
        P[0] = (P[0] + a) % p
        base = conv(D, conv(P, subrow(M, N + [0] * 4, 1)))
        PV = conv(P, V)
        read = [
            (w + get(PV, i, 0) + a * a * get(D, i, 0)) % p for i, w in enumerate(base)
        ]
        assert all(read[i] == Y[i] for i in (*J5, 15, *range(17, 33)))
        for i, (f, g) in pairs.items():
            pivot = i if i in ODD_FLAGS else 5
            b = (Y[pivot] - read[pivot]) * pow(D[pivot], -1, p) % p
            first = 5 if i in ODD_FLAGS else i
            assert f == delta * (Y[first] - read[first] - b * get(D, first, 0)) % p
            assert (
                g
                == delta
                * (Y[3] - read[3] - b * D[3])
                * (1 if i in ODD_FLAGS else x)
                % p
            )
    return M5, pairs


def cross_section(x, q=q):
    V = high(x, 0, 0, q=q)[3]
    U = (high(x, 1, 0, q=q)[3] - V) % p
    if not U:
        return None
    y = -V * pow(U, -1, p) % p
    g = high(x, y, 0, q=q)[4]
    sigma = U * (high(x, y, 1, q=q)[4] - g) % p
    numerator = U * U * g % p
    K = U * U * sigma % p
    if not K:
        return None
    c = -numerator * pow(U * sigma, -1, p) % p
    D, L, T, F, G = high(x, y, c, q=q)
    assert F == G == 0
    h = (D[3] - A * L[1] - x * L[2] + 2 * L[1] * L[2]) % p
    values = [
        determinants(x, D, L, T, z * pow(K, -1, p) % p, q) for z in (0, 1, -1, 2, 3)
    ]
    M5 = values[0][0]
    assert all(M == M5 for M, _ in values)
    delta = K * det(M5) % p

    def interpolate_z(v, factor):
        a, b, c, d, e = v
        u2 = (half * (b + c) - a) % p
        u3 = (d - a - 4 * u2 - b + c) * pow(6, -1, p) % p
        u1 = ((b - c) * half - u3) % p
        assert (a + 3 * u1 + 9 * u2 + 27 * u3 - e) % p == 0
        return tuple(factor * z % p for z in (a, u1, u2, u3))

    out = {}
    for i in FLAGS:
        a, b = zip(*(t[i] for _, t in values), strict=True)
        factor = K**4 if i in ODD_FLAGS else K**3 * (1 if i == 14 else U)
        f = interpolate_z(a, factor)
        if i in EVEN_FLAGS:
            assert not f[3]
            f = f[:3]
        out[i] = (f, interpolate_z(b, K**4))
    return x, (U, V, sigma, numerator, h, D[3], delta), out


def fit(xs, ys, limit):
    """Newton interpolation plus independent evaluations beyond the bound."""
    assert len(xs) == len(ys) > limit + 1
    f = Poly([], p)
    g = ONE
    for x, y in zip(xs[: limit + 1], ys[: limit + 1], strict=True):
        f += g * ((y - int(f(x))) * pow(int(g(x)), -1, p) % p)
        g *= XX - x
    assert f.degree() <= limit and all(f(x) == y for x, y in zip(xs, ys, strict=True))
    return f


def resultant(f, g):
    rows = sylvester(f, g, Poly([], p))
    n = len(rows)

    @cache
    def minor(mask):
        if not mask:
            return ONE
        i = n - mask.bit_count()
        out, sign = Poly([], p), 1
        for j, z in enumerate(rows[i]):
            if mask >> j & 1:
                if z:
                    out += z * minor(mask ^ (1 << j)) * sign
                sign = -sign
        return out

    ans = minor((1 << n) - 1)
    for x in (1, 7, 13, 17):
        a, b = (Poly([int(z(x)) for z in t], p) for t in (f, g))
        if a.degree() == len(f) - 1 and b.degree() == len(g) - 1:
            assert a.resultant(b) == ans(x)
    return ans


def coprime(a, b):
    assert a.gcd(b) == ONE


def simple(a):
    coprime(a, a.derivative())


def recover(f, g, P):
    """Independently recover the unique common z over every x in the witness."""

    def trim(v):
        while v and not v[-1]:
            v.pop()
        return v

    a, b = list(f), list(g)
    while b:
        inv = mod_inv(b[-1], P)
        while len(a) >= len(b):
            j = len(a) - len(b)
            w = a[-1] * inv % P
            for i, t in enumerate(b):
                a[j + i] = (a[j + i] - w * t) % P
            trim(a)
        a, b = b, a
    assert len(a) == 2
    z = -a[0] * mod_inv(a[1], P) % P
    for t in (f, g):
        assert not eval_mod(t, z, P)
    return z


def mod_inv(a, mod):
    g, v, _ = a.xgcd(mod)
    assert g == ONE
    return v


def eval_mod(f, t, mod):
    # f may be a list of polynomials or a scalar polynomial.
    v = Poly([], p)
    for c in reversed(list(f)):
        v = (v * t + c) % mod
    return v


def full_readback(P, z, pred, high_data):
    """Reconstruct all ordered B entries over F_p[x]/P, with no root finding."""
    U, V, sigma, num, h, chi, delta = high_data
    K = U**2 * sigma
    x = XX
    y = -V * mod_inv(U, P) % P
    c = -num * mod_inv(U * sigma, P) % P
    m = z * mod_inv(K, P) % P
    D, L, T, F, G = high(x, y, c, P)
    assert not F % P and not G % P
    assert not (chi - D[3]) % P
    coprime(P, x * h * q)
    M = T[12::-1]
    M[0] = (M[0] + m) % P
    N = [q * u for u in D]
    N[4] += qi * m
    N[2] += qi * (L[2] * m - T[14])
    N[1] += qi * (L[1] * m - T[15])

    def current():
        W = [u + get(N, i, 0) for i, u in enumerate(M)]
        return W, conv(D, conv(W, [u - get(N, i, 0) for i, u in enumerate(M)], P), P)

    W, base = current()
    DN = conv(D, N, P)

    def row(i):
        v = [get(W, i - j, 0) for j in (0, 1, 2, 4)] + [
            -2 * DN[i] + 2 * m * qi * get(W, i, 0),
            Y[i] - base[i],
        ]
        return [w * ONE % P for w in v]

    B = [row(i) for i in J5]

    # A local determinant needs no pivot inside the product algebra.
    def det_poly(rows):
        @cache
        def minor(mask):
            if not mask:
                return ONE
            i = len(rows) - mask.bit_count()
            out = Poly([], p)
            sign = 1
            for j, v in enumerate(rows[i]):
                if mask >> j & 1:
                    out += sign * v * minor(mask ^ (1 << j))
                    sign = -sign
            return out % P

        return minor((1 << len(rows)) - 1)

    det0 = det_poly([R[:5] for R in B])
    assert not (K * det0 - delta) % P
    inv = mod_inv(det0, P)
    vals = [
        det_poly([R[:j] + [R[5]] + R[j + 1 : 5] for R in B]) * inv % P for j in range(5)
    ]
    R = row(8)
    b = (R[5] - sum(w * v for w, v in zip(R[:5], vals, strict=True))) % P
    v0, v1, v2, v4, a = vals
    N[0] += a
    W, base = current()
    pv = conv(W, [(v0 + 2 * m * qi * a) % P, v1, v2, 0, v4], P)
    for i in (3, *range(5, 33)):
        out = base[i] + get(pv, i, 0) + (b + a * a) * get(D, i, 0)
        assert not (ONE * (out - pred.get(i, Y[i]))) % P
    print("187 complete ordered polynomial readbacks verified.")


def check_readback(data, high_data):
    """Check the plane and its three rational readouts in the witness algebra."""
    U, _, sigma, *_, delta = high_data
    K = U**2 * sigma
    P, _, z = data[8]
    P = P / P.leading_coefficient()
    vals = {i: eval_mod(data[i][1], z, P) for i in FLAGS}
    assert not vals[8]
    # f_i=U^extra K^2 Delta (Y_i-pred_i), i=14,12,10.
    pred = {
        i: (Y[i] - vals[i] * mod_inv(K**2 * delta * (1 if i == 14 else U), P)) % P
        for i in EVEN_FLAGS
    }
    # Subtract the i=8 fifth row from its i=6 analogue.
    pred[6] = (Y[6] + A * vals[6] * mod_inv(XX * K**3 * delta, P)) % P
    full_readback(P, z, pred, high_data)
    t = pred[14]
    n = P.degree()
    M = nmod_mat(
        [
            [int(v[k]) for k in range(n)]
            for v in (t.left_shift(j) % P for j in range(n))
        ],
        p,
    ).transpose()
    ch = M.charpoly()
    simple(ch)
    assert ch.degree() == n == 187 and not eval_mod(ch, t, P)
    # At each scalar b away from the spectrum, adj(b-M) acts by ch(b)/(b-t).
    # Trace of multiplication by v is coeff_{n-1}(P'v mod P) for monic simple P.
    xs = [i for i in range(1, n + 10) if ch(i)]
    dual = [(P.derivative() * mod_inv(i - t, P) * int(ch(i))) % P for i in xs]
    der = eval_mod(ch.derivative(), t, P)
    for i in (12, 10, 6):
        ys = [int((v * pred[i] % P)[n - 1]) for v in dual]
        g = fit(xs, ys, n - 1)
        assert eval_mod(g, t, P) == der * pred[i] % P
    print("Y14 separates all 187 points. Three trace readouts verified.")


def verify_poles(pairs, U, sigma, delta, chi):
    """Trigonal curve and the places over x=infinity, U, sigma, Delta, g3."""
    g = pairs[14][1]
    a, b, c, d = g
    assert [v.degree() for v in g] == [57, 44, 31, 18]
    G = Poly([int(v[57 - 13 * i]) for i, v in enumerate(g)], p)
    assert G.degree() == 3
    simple(G)
    simple(d)
    coprime(d, c * U * sigma * delta * XX)
    discriminant = (
        b * b * c * c
        - 4 * a * c**3
        - 4 * d * b**3
        + 18 * a * b * c * d
        - 27 * a * a * d * d
    )
    assert (
        discriminant.degree() == 150
        and int(discriminant.leading_coefficient()) == 158244
    )
    simple(discriminant)
    coprime(discriminant, U * sigma * delta * d)
    for i, (f, q0) in pairs.items():
        if i in EVEN_FLAGS:
            assert q0 == g
        else:
            assert [XX * w - chi * v for v, w in zip(f, q0, strict=True)] == g
        coprime(d, f[-1])
        bound = {6: 56, 8: 56, 10: 46, 12: 46, 14: 42}[i]
        face = Poly([int(v[bound - 13 * j]) for j, v in enumerate(f)], p)
        coprime(G, face)
    print("Simple cubic discriminant degree 150. Pole guards and faces verified.")


def verify_guard_escape(h):
    """A signed q of large modulus avoids h=0, for arbitrary fixed low inputs."""
    x = int(-h[0] / h[1])
    xs = list(range(1, 22))
    samples = [cross_section(x, q0) for q0 in xs]
    assert len({b[:3] for _, b, _ in samples}) == 1
    assert all(not b[4] for _, b, _ in samples)
    for i in ODD_FLAGS:
        faces = []
        for j in (0, 1):
            cs = []
            for k in range(4):
                ys = [
                    pow(u, 4, p) * v[i][j][k] % p
                    for u, (_, _, v) in zip(xs, samples, strict=True)
                ]
                bound = 12 - 3 * k
                cs.append(int(fit(xs, ys, bound)[bound]))
            faces.append(Poly(cs, p))
        assert all(v.degree() == 3 for v in faces)
        assert int(faces[0].resultant(faces[1])) == {6: 477827, 8: 840332}[i]
    print("No common cubic direction on h=0 at large signed q.")


def verify_specialization():
    assert isprime(p)
    xs, data, pairs = zip(
        *(t for j in range(1, 68) if (t := cross_section(j))), strict=True
    )
    high = [
        fit(xs, ys, n)
        for ys, n in zip(zip(*data, strict=True), (2, 3, 5, 9, 1, 1, 16), strict=True)
    ]
    U, V, sigma, num, h, chi, delta = high
    assert [f.degree() for f in high] == [2, 3, 5, 9, 1, 1, 16]
    assert int(delta.leading_coefficient()) == 28492
    simple(U * sigma * delta)
    coprime(U, V)
    coprime(sigma, num)
    coprime(XX, chi)
    coprime(XX, h)
    print("High pivots U, sigma, Delta", U.degree(), sigma.degree(), delta.degree())
    table = {}
    polys = {}
    for i in FLAGS:
        if i in ODD_FLAGS:
            bounds = ((56, 43, 30, 17), (56, 43, 30, 17))
            expected = 187
        else:
            bounds = ((42, 29, 16) if i == 14 else (46, 33, 20), (57, 44, 31, 18))
            expected = 130 if i == 14 else 142
        f, g = [
            [
                fit(xs, col, n)
                for col, n in zip(
                    zip(*(pair[i][j] for pair in pairs), strict=True),
                    degrees,
                    strict=True,
                )
            ]
            for j, degrees in enumerate(bounds)
        ]
        coprime(f[-1], g[-1])
        polys[i] = (f, g)
        coprime(delta, f[-1])
        if i in ODD_FLAGS:
            coprime(delta, g[-1] * (f[3] * g[2] - f[2] * g[3]))
        else:
            # The second cleared cubic is independent of the even readout.
            coprime(XX * h, U * sigma * delta * g[-1])
        raw = resultant(f, g)
        P, rem = divmod(raw, delta**2)
        assert not rem and raw.degree() == expected + 32 and P.degree() == expected
        assert (
            int(P.leading_coefficient())
            == {6: 95485, 8: 401407, 10: 775436, 12: 320049, 14: 171505}[i]
        )
        simple(P)
        coprime(P, U * sigma * delta * XX * h * f[-1] * g[-1])
        z = recover(f, g, P)
        table[i] = (P, f, z)
        print(
            "slot",
            i,
            "coefficients",
            [v.degree() for v in f],
            [v.degree() for v in g],
            "raw",
            raw.degree(),
            "quotient",
            P.degree(),
            "LC",
            int(P.leading_coefficient()),
        )
    check_readback(table, high)
    verify_poles(polys, U, sigma, delta, chi)
    verify_guard_escape(h)
    print("All modular guards, divisions, separated roots and inverse checks passed.")


def verify_orders():
    # The four possibilities in FOUR.md §8.5, with the first two median
    # rows combined. Column order is (6,8,10,12,14).
    places = [
        (16, (1, 1, 1, 1, 1)),
        (18 + 15, (3, 3, 2, 2, 2)),
        (6, (6, 6, 5, 5, 4)),
        (3, (12, 12, 10, 10, 8)),
    ]
    totals = [sum(n * v[i] for n, v in places) for i in range(5)]
    assert totals == [187, 187, 142, 142, 130]
    assert sum(n * (v[1] - v[4]) for n, v in places) == 57
    baseline = perturbed = 0
    for n, v in places:
        base = [k * h for k, h in zip((2, 2, 4, 2, 2), v, strict=True)]
        assert max(base) == base[2] and base.count(base[2]) == 1
        change = 3 * v[1] - max(base)
        assert change == 1 if n == 33 else change < 0
        baseline += n * max(base)
        perturbed += n * max(max(base), 3 * v[1])
    assert (baseline, perturbed) == (568, 601)
    print("Pole totals", totals, "scalar lengths", baseline, perturbed)


if __name__ == "__main__":
    verify_bounds()
    verify_specialization()
    verify_orders()
