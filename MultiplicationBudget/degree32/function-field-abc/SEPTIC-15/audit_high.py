"""Independent QQ calculations for SEPTIC-15, without upstream code.

K = q^2, U = q^3 Z, delta = K(M-S), G = q^5 times the reduced gradient.
"""
from flint import fmpq as Q
from flint import fmpq_mpoly_ctx
from flint import fmpq_poly as P

if not __debug__:
    raise RuntimeError("Enable assertions")

VARIABLES = ("u", "w", "l", "g")
PARAMS = ("K", "a", "b") + tuple(f"s{i}" for i in range(1, 15)) + tuple(
    f"r{i}" for i in (7, *range(9, 16))
)
CTX = fmpq_mpoly_ctx.get(VARIABLES + PARAMS)
u, w, l, g, K, a, b, *rest = CTX.gens()
zero, one = CTX.constant(0), CTX.constant(1)
S = [zero, *rest[:14], zero, one]
R = [zero] * 7 + [rest[14], zero] + rest[15:]
e = [zero, b, a, zero, one]


def at(A, B, n):
    return sum(A[i] * B[n - i] for i in range(max(0, n - len(B) + 1), min(n + 1, len(A))))


def mul(A, B):
    return [at(A, B, j) for j in range(len(A) + len(B) - 1)]


def divide(A, B):
    """Monic division and X^(-1) coefficient."""
    assert B[-1] == 1
    r = list(A)
    d = len(B) - 1
    h = [zero] * (len(A) - d)
    for j in reversed(range(len(h))):
        h[j] = r[j + d]
        for i in range(d):
            r[i + j] -= h[j] * B[i]
    return h, r[d - 1]


def high():
    D, D1 = divide(S, e)
    Z, Z1 = divide(S, mul(e, e))
    T = divide(S, mul(mul(e, e), e))[1]
    for j in (4, 2, 1, 0):
        D[j] = Z[j] = zero
    x, y = S[14], S[13]
    p, h = x - 4 * a, y - 4 * b
    assert Z[6] == x - 2 * a and Z[5] == y - 2 * b
    F = [K * D[j] - (l * Z[j] if j <= 8 else 0) for j in range(13)]
    F[6] += u
    F[5] += w
    U = [K * f for f in F]
    U[4] = g
    U[3] = zero
    # Obtain delta from 2 K^2 S delta + K delta^2 = U^2 + K^3 R at degrees >=16.
    delta = [zero] * 9
    for j in reversed(range(9)):
        delta[j] = (
            at(U, U, 16 + j) - K * at(delta, delta, 16 + j)
        ) / (2 * K**2) - at(S, delta, 16 + j)

    def residue(j):
        return K**3 * R[j] + at(U, U, j) - K * at(delta, delta, j) - 2 * K**2 * at(S, delta, j)

    # Solve for U_3, U_2, U_1. Keep U_0 = -r12 / (2 K^2) factored.
    for j in (3, 2, 1):
        U[j] = -residue(12 + j) / (2 * K**2)
        assert not residue(12 + j)
    assert U[3] == K * (K * D[3] - l * Z[3] + T * l - (K * Z1 + R[15]) / 2 + b * u + a * w)
    r12 = residue(12)

    def H(j):
        return residue(j) - D[j] * r12

    E0 = H(11) / K**2
    E1, E2 = H(10) / K, H(9) / K
    E3 = H(7) / K - 2 * b * E1 - 2 * a * E2
    C = T * l**2 - (K * Z1 + R[15]) * l + T * K**3 / 4 + K**2 * D1 - K * divide(mul(e, R), S)[1]
    assert E0 == 2 * u * w - C
    # Build the four derivatives using the coefficient pairing with 1/M.
    pair = {
        4: H(11),
        5: H(10),
        6: H(9) - x * H(11),
        8: H(7) - x * H(9) - y * H(10) + (x**2 - S[12]) * H(11),
    }
    G = [sum(Hj * U[j].derivative(i) for j, Hj in pair.items()) / K**2 for i in range(4)]
    assert G == [E2 - K*x*E0, E1, -E3 + K*(S[12] - 2*a*x)*E0, E0]
    assert all(G[i].derivative(j) == G[j].derivative(i) for i in range(4) for j in range(i))
    phi = zero
    for i, Gi in enumerate(G):
        phi += CTX.from_dict({
            m: c / (m[i] + 1) for m, c in Gi.to_dict().items() if not any(m[:i])
        }) * CTX.gens()[i]
    assert all(phi.derivative(i) == G[i] for i in range(4))
    psi = phi - g * E0
    assert not psi.derivative(3)
    assert max(sum(m[:3]) for m in psi.monoms()) == 4
    top = CTX.from_dict({m: c for m, c in psi.to_dict().items() if sum(m[:3]) == 4})
    assert top == l**3 * (p * w + h * u) - p * h * l**4 / 2 - 2 * l**2 * u * w
    assert psi.derivative(0).derivative(0).derivative(0) == 2 * K * (3 * b - y)
    assert psi.derivative(1).derivative(1).derivative(1) == 2 * K
    print("Universal gradient, quadric and two cubic coefficients OK")
    return G, C, U, r12, delta, (T, p, h, p*h - 2*T, 3*b - y), psi


PLANE = fmpq_mpoly_ctx.get(("u", "l"))
t, z = PLANE.gens()


def univariate(r):
    cs = [0] * (int(r.degrees()[1]) + 1)
    for (i, j), c in r.to_dict().items():
        assert i == 0
        cs[int(j)] = c
    return P(cs)


def eliminate(data, point):
    G, C, _, _, _, guards, _ = data
    pt = dict(zip(PARAMS, point))
    assert all(f.subs(pt) for f in guards)
    c = C.subs(pt).project_to_context(PLANE)
    C1 = univariate(c)
    assert C1.discriminant()
    # On 2uw=C, the remaining two equations multiplied by suitable powers of u.
    def subst(f, m):
        return sum(
            coeff * t**(m+i-j) * (c/2)**j * z**k
            for (i, j, k, *_), coeff in f.subs({**pt, "g":0}).to_dict().items()
        )

    x = subst(G[0], 4) - c * subst(G[1], 2) / 2
    y = 2 * subst(G[2], 3) + c.derivative(1) * subst(G[1], 2)
    n, r = divmod(univariate(x.resultant(y, 0)), C1**8)
    assert not r and n.degree() == 22
    assert n.gcd(n.derivative()).degree() == n.gcd(C1).degree() == 0

    # Also exclude the two axes over roots of C. Eliminate g via C' g = psi_l.
    for ax, other in (("u", "w"), ("w", "u")):
        def on_axis(f, ax=ax, other=other):
            return f.subs({**pt, "g": 0, other: 0}).project_to_context(PLANE, {ax: "u", "l": "l"})

        i = int(ax == "w")
        A = on_axis(G[i])
        B = c.derivative(1) * on_axis(G[1-i]) + 2*t*on_axis(G[2])
        assert univariate(A.resultant(B, 0)).gcd(C1).degree() == 0
    return n / n.leading_coefficient(), x, y, C1


def sign(f):
    return 1 if f > 0 else (-1 if f < 0 else 0)


def tarski(n, v=1):
    """Sum sign(v) over the real zeros of squarefree n, v a unit mod n."""
    x, y = n, (n.derivative() * v) % n
    result = 0
    while y:
        if (x.degree() + y.degree()) % 2:
            result += sign(x.leading_coefficient() * y.leading_coefficient())
        x, y = y, -(x % y)
        if y:
            y = y / abs(y.leading_coefficient())
    assert x.degree() == 0
    return result


def inverse(f, n):
    d, a, _ = f.xgcd(n)
    assert d == 1
    return a % n


def recover(x, y, n):
    """Euclidean algorithm in (QQ[l]/n)[u]. Every division needs a unit."""
    def coeffs(F):
        out = [P() for _ in range(int(F.degrees()[0]) + 1)]
        for (i, j), coeff in F.to_dict().items():
            out[int(i)][int(j)] = coeff
        return out

    A, B = coeffs(x), coeffs(y)
    while B:
        inv = inverse(B[-1], n)
        while A and len(A) >= len(B):
            factor = (A[-1] * inv) % n
            for i in range(1, len(B)+1):
                A[-i] = (A[-i] - factor * B[-i]) % n
            while A and not A[-1]:
                A.pop()
        A, B = B, A
    assert len(A) == 2
    return (-A[0] * inverse(A[1], n)) % n


def det(B, n):
    """Subset expansion over QQ[l]/n."""
    dp = {0:P([1])}
    for row in B:
        nxt = {}
        for used, value in dp.items():
            for j, c in enumerate(row):
                if (used >> j) & 1 or not c:
                    continue
                new = used | (1 << j)
                w = value*c % n
                if (used >> j).bit_count() % 2:
                    w = -w
                nxt[new] = nxt.get(new, P()) + w
        dp = nxt
    return dp[(1 << len(B))-1]


def witness(data, point, check_hankel):
    assert point[:3] == [1, 0, 0]  # q=1, a=b=0
    G, _, U, r12, delta, _, _ = data
    n, x, y, c = eliminate(data, point)
    pt = dict(zip(PARAMS, point))
    uu = recover(x, y, n)
    ww = c * inverse(2 * uu, n) % n
    zz = P([0, 1])
    args = [uu, ww, zz, P()]

    def ev(f):
        result = P()
        for mon, coeff in f.subs(pt).to_dict().items():
            term = P([coeff])
            for power, coord in zip(mon, args):
                for _ in range(power):
                    term = (term * coord) % n
            result += term
        return result

    args[3] = -ev(G[1]) * inverse(2 * uu, n) % n
    assert not any(ev(f) for f in G)
    reduced = det([[ev(gi.derivative(j)) for j in range(4)] for gi in G], n)
    Z = [ev(f) for f in U]
    Z[0] = -ev(r12) / 2
    M = [ev(f) for f in S]
    for i, h in enumerate(delta):
        M[i] += ev(h)
    for i in (15, 14, 13, 12, 11, 10, 9, 7):
        assert not ((at(M, M, i) - at(Z, Z, i)) % n - ev(at(S, S, i) + R[i]))

    if check_hankel:
        # Direct Hessian on all 22 points at once for each totally real fiber.
        W = [0, 1, 2, 3, 4, 5, 6, 8]
        h = [P() for _ in range(17)]
        for i in range(3, 17):
            top = Z[15-i] if i <= 15 else P()
            h[i] = (top - sum(M[16-j]*h[i-j] for j in range(1, i-2))) % n
        H = det([[2*h[i+j] for j in W] for i in W], n)
        assert H == 16 * reduced

    # Recover the octic and check both genuine-gate guards.
    d, f, z0 = pt["s14"], pt["s13"], pt["s11"]
    vden = Z[3] - pt["s7"] + zz*z0 - f*uu - d*ww
    V = 2*uu*ww * inverse(vden, n) % n
    alpha, beta = uu * inverse(V, n) % n, ww * inverse(V, n) % n
    A, B = d + alpha, f + beta
    chi = z0 + f*alpha + d*beta + 2*alpha*beta

    def guard(k, m):
        return (chi - A*m - B*k + 2*k*m) % n

    for val in (alpha, beta, guard(0, 0), guard(d-A, f-B)):
        assert n.gcd(val).degree() == 0
    # With q=1, signs agree with those of det H.
    total, index = tarski(n), tarski(n, reduced)
    weighted, signs = tarski(n, uu), tarski(n, reduced*uu)
    print("Delta, real points, index, counts weighted by sign(u):",
          c.discriminant(), total, index, weighted, signs, flush=True)
    return c.discriminant(), total, index, weighted, signs


def family(eps, disc):
    # 2uw=C, D=C/2. Restriction = (-y u^3 + w^3)/3 + D' u^2
    #   + (y u + x w)(l^3 - 3l + 5) + h(l)
    # where h = -(xy/2+T) l^4 + xy l^2.
    assert disc in (1,-1)
    d2 = eps
    d1, d0 = (-7*eps, 12*eps) if disc == 1 else (0, eps**3)
    x, y = Q(-9, 4), Q(-27, 8)
    T = 2*d2
    s9 = -T*x/2
    s7 = 6*d1 - s9*x
    r15 = -2*d1 - s7
    s6 = -3*x - 3*x/4
    s5 = -3*y - 3*y/4 + x*(r15 - s7)/2
    s3 = -x*y - (x*s5 + y*s6 + T - x**2*r15)/2 - 3*x*y/4 - 2*d0
    r11 = s3 + T/4 - x**2*r15 - 2*d0
    r10 = 5*x + T*r15 - 2*x*y*r15
    r9 = 5*y + s3*x/2 + s9/4 + T*x/8 - y**2*r15 + x**3*r15/2 + x*r11/2
    r7 = s7/4 + s9*x/4 - T*y*r15 + r15/2
    return [1, 0, 0, 0, 0, s3, 0, s5, s6, s7, 0, s9, 0, T, 0, y, x,
            r7, r9, r10, r11, 0, 0, 0, r15]


def check_family(data):
    """Verify the restricted potential as a polynomial identity in epsilon."""
    _, C, *_, psi = data
    eps = g  # unused in C and psi
    for disc, dd in ((1, eps*(l-3)*(l-4)), (-1, eps*(l*l + eps**2))):
        args = [u, w, l, g] + [
            CTX.constant(c) if isinstance(c, (Q, int)) else c for c in family(eps, disc)
        ]
        assert C.compose(*args) == 2*dd
        phi = psi.compose(*args)
        # Reduce modulo uw = D and discard the additive constant.
        reduced = zero
        for m, coeff in phi.to_dict().items():
            k = min(m[0], m[1])
            reduced += coeff * u**(m[0]-k) * w**(m[1]-k) * l**m[2] * g**m[3] * dd**k
        x, y = Q(-9, 4), Q(-27, 8)
        target = ((-y*u**3 + w**3)/3 + dd.derivative(2)*u**2
                  + (y*u + x*w)*(l**3 - 3*l + 5) - (x*y/2 + 2*eps)*l**4 + x*y*l**2)
        assert reduced - reduced.subs({0: 0, 1: 0, 2: 0}) == target


# Changes to (R7, R9, R10), ordered by increasing real cardinality.
SHIFTS = {
    1: [(-500, 0, 0), (-50, 0, 0), (-2, 41, -70), (-20, 0, 0), (Q(118, 5), 0, 0),
        (10, 0, 0), (5, 0, 0), (1, 0, 0), (-1, 0, 0), (0, 0, 0)],
    -1: [(-62, -62, 23), (-50, 0, 0), (-2, 41, -70), (-20, 0, 0), (-15, -72, -2),
         (10, 0, 0), (5, 0, 0), (2, 0, 0), (1, 0, 0), (-2, 0, 0), (0, 0, 0)],
}


if __name__ == "__main__":
    data = high()
    check_family(data)
    for disc, lo in [(1, 4), (-1, 2)]:
        for nr, shift in zip(range(lo, 23, 2), SHIFTS[disc], strict=True):
            point = family(Q(1, 200), disc)
            for i, change in enumerate(shift):
                point[17+i] += change
            D, total, index, split, signed_split = witness(data, point, nr == 22)
            assert D == (Q(1, 10000) if disc == 1 else Q(-1, 100000000))
            assert total == nr and index == lo
            if disc == -1:
                assert signed_split == 0
                assert (total + split) % 4 == (total - split) % 4 == 2
            if nr == 22:
                assert split == (-2 if disc == 1 else 0)
    print("All 21 high fibers verified.")
