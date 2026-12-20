"""Exact checks for MOMENTS.md. No external files. Use python-flint with asserts enabled."""

from flint import fmpq as Q
from flint import fmpq_mat as Mat
from flint import fmpq_poly as Pol

X = Pol([0, 1])
W = [0, 1, 2, 3, 4, 5, 6, 8]
E = [0, 1, 2, 4]
O = [i for i in range(16) if i not in W]


def sub(H, i, j):
    return Mat([[H[a, b] for b in j] for a in i])


def signature(A):
    """Return (positive minus negative index, nullity) by symmetric elimination."""
    A = Mat(A)
    n = A.nrows()
    s = 0
    while n > 0:
        i = next((j for j in range(n) if A[j, j]), None)
        if i is None:
            t = next(([a, b] for a in range(n) for b in range(a) if A[a, b]), None)
            if t is None:
                break
        else:
            t = [i]
            s += 1 if A[i, i] > 0 else -1
        rest = [j for j in range(n) if j not in t]
        if not rest:
            n = 0
            break
        A = sub(A, rest, rest) - sub(A, rest, t) * sub(A, t, t).inv() * sub(A, t, rest)
        n = A.nrows()
    return s, n


def bezout(P, F):
    return Mat(
        [
            [
                sum(
                    P[i + 1 + j - k] * F[k] - F[i + 1 + j - k] * P[k]
                    for k in range(j + 1)
                )
                for j in range(16)
            ]
            for i in range(16)
        ]
    )


def chart_det(M, N, L, D, T, delta):
    """J14 derivative for M^2-N^2+D mod E, using its no-constant half-difference."""
    Z = N - N[0]
    j = N[8]
    omega = delta + j
    alpha = L[0] - delta
    r, s = -2 * N[0], 1 - 2 * N[0] * j
    e = L - L[0]
    C = [X**6, X**5, X**3] + [Pol([])] * 24
    U = [
        (T[9] - 2 * D[5]) * X**7,
        (T[10] - 2 * D[6]) * X**7,
        X**7,
        X**10 + D[5] * X**7,
        X**9 + D[6] * X**7,
        X**6,
        X**5,
        X**3,
    ] + [Pol([])] * 19
    row = [3] + list(range(5, 31))
    mat = []
    for i, (u, c) in enumerate(zip(U, C)):
        m = (u + omega * c) * e + alpha * u
        n = u + j * c
        if i in [8, 9]:
            m += (T + omega * D) * X ** (10 - i)
        if i == 10:
            m += D * e
        if i == 11:
            m += T
        if 12 <= i < 20:
            m += X ** W[i - 12]
        if i == 20:
            n += T
        if i == 21:
            n += D
        if 22 <= i < 25:
            n += X ** [4, 2, 1][i - 22]
        out = 2 * M * m - 2 * Z * n + r * u + s * c
        if i == 25:
            out += T
        if i == 26:
            out += D
        mat.append([out[k] for k in row])
    return Mat(mat).det()


def test(M, N, L, d0):
    """Test a monic half-difference, its recovered gates, and both Hessians."""
    assert M[16] == N[12] == 1
    assert M.degree() == 16 and M[15] == 0 and N.degree() == 12 and N[11] == 0
    G = M - L * N
    assert G.degree() <= 10
    a, b = L[2], L[1]
    x, y, z = M[14], M[13], M[11]
    d, f = N[10], N[9]
    den = G[7] - (d - a) * G[9] - (f - b) * G[10]
    assert den * G[10] * G[9] * b
    delta = 2 * G[10] * G[9] / den
    A, B = d - a + G[10] / delta, f - b + G[9] / delta
    chi = N[7] - A * f - B * d + 2 * A * B

    def guard(k, l):
        return chi - A * l - B * k + 2 * k * l

    assert guard(d - A, f - B) * guard(a, b)
    D = X**8 + A * X**6 + B * X**5 + chi * X**3
    T = N - N[8] * D - sum(N[i] * X**i for i in E)
    S = M - (T + (delta + N[8]) * D) * (X**4 + a * X**2 + b * X) - (L[0] - delta) * T
    assert S.degree() <= 8 and S[7] == 0
    P, F = M + N, M - N
    Y = P * F + D
    Z = N - N[0]
    Y0 = M * M - Z * Z - 2 * N[0] * T + (1 - 2 * N[0] * N[8]) * D
    assert all(Y0[j] == Y[j] for j in range(33) if j not in E)
    # Ordinary centered high labels and the formal-square-root remainder.
    R = Y
    root = Pol([0])
    for i in range(16, -1, -1):
        c = Q(1) if i == 16 else R[16 + i] / 2
        root += c * X**i
        R = Y - root**2
    assert R.degree() <= 14 and all(root[j] == 0 for j in [14, 13, 12, 11, 10, 9, 7])
    assert P.gcd(P.derivative()).degree() == F.gcd(F.derivative()).degree() == 0
    g, U, _ = F.xgcd(P)
    assert g == 1
    # Coefficient of X^15 in X^k/F mod P gives the kth signed root moment.
    seq = [((X**i * U) % P)[15] for i in range(31)]
    J16 = Mat([[seq[i + j] for j in range(16)] for i in range(16)])
    B16 = bezout(P, F)
    assert J16.inv() == B16
    h = [((X**i * N) % M)[15] for i in range(17)]
    H = Mat([[2 * h[i + j] for j in W] for i in W])
    C = Mat([[M[16 - i + j] if j <= i else 0 for j in W] for i in W])
    assert sub(B16, O[::-1], O[::-1]) == -C * H * C.transpose()
    J = sub(J16, W, W)
    sj, nj = signature(J)
    sh, nh = signature(H)
    assert signature(J16) == (d0, 0)
    assert nj == nh and sj - sh == d0 and abs(sh) + nh <= 2
    assert J.det() == H.det() * J16.det()
    vals = [((X**i * M) % N)[11] for i in range(23)]
    A4 = Mat([[vals[i + j] for i in E] for j in E])
    K = Mat([[vals[i + j] for i in range(12)] for j in range(12)])
    assert signature(K) == (d0, 0)
    assert signature(A4) == (-sh, nh)
    assert H.det() == 256 * A4.det()
    # Constant scaling is an identity check on the two matrix formulas.
    # No circuit or frozen-label claim is needed for the rescaled pair.
    for q in (Q(3, 2), Q(-2)):
        Nq = q * N
        Hq = Mat([[2 * ((X ** (i + j) * Nq) % M)[15] for i in W] for j in W])
        Eq = Mat([[((X ** (i + j) * M) % Nq)[11] / q for i in E] for j in E])
        basis_q = [X**i for i in range(4)] + [(X**i * M) // Nq for i in E]
        Uq = Mat([[p[i] for i in W] for p in basis_q])
        assert Uq.det() == 1 / q**4
        assert sub(Uq * Hq * Uq.transpose(), range(4, 8), range(4, 8)) == -2 * Eq
        assert Hq.det() == 256 * q**12 * Eq.det()
    basis = [X**i for i in range(4)] + [(X**i * M) // N for i in E]
    U = Mat([[p[i] for i in W] for p in basis])
    reduced = U * H * U.transpose()
    assert U.det() == 1
    assert not any(reduced[i, j] for i in range(4) for j in range(4, 8))
    assert sub(reduced, range(4, 8), range(4, 8)) == -2 * A4
    xi = {8: 2 * (chi - A * B + x * y - z), 6: B - y, 5: A - x, 3: Q(2)}
    m = Mat([[h[i] for i in W]])
    n = Mat([[L[i] for i in W]]) * H / 2
    assert n == delta * (2 * m - Mat([[xi.get(i, 0) for i in W]]))
    v = {8: Q(1), 6: x - A, 5: y - B, 3: z - chi - y * A - x * B + 2 * A * B}
    vt = Mat([[v.get(i, 0)] for i in W])
    assert (m * vt)[0, 0] == (n * vt)[0, 0] == 0
    assert (N % D)[7] == (G % D)[7] == 0
    assert chart_det(M, N, L, D, T, delta)
    return (sj, sh, nj), (T, D, L, delta, m, n)


def roots(N):
    """Isolate all 12 simple poles by disjoint sign-changing intervals."""
    out = []
    for k in range(-6, 7):
        if not k:
            continue
        l, r = k - Q(1, 8), k + Q(1, 8)
        a = N(l)
        assert a * N(r) < 0
        for _ in range(120):
            m = (l + r) / 2
            if N(m) * a > 0:
                l = m
            else:
                r = m
        out.append((l, r))
    return out


def examples():
    common = None
    pairs = set()
    u = Q(1, 100000)
    N0 = Pol([1])
    for k in range(1, 7):
        N0 *= X**2 - k * k
    N0 += u * (X**9 - 182 * X**7 + 4000 * X**5 + 955019 * X**3)
    L = X**4 + 91 * X**2 - u * X + 5278
    for w, I, h0 in [
        (-3877632, [3, 4, 5, 7], -2),
        (-3877632, [0, 1, 2, 3], 0),
        (-23889696, [1, 9, 10, 11], 2),
    ]:
        N = N0 + (u * w) * X
        intervals = roots(N)
        t = [(a + b) / 2 for a, b in intervals]
        other = [j for j in range(12) if j not in I]
        P = N * L
        m1, m2 = -P[10], -P[9]
        m4 = -P[7] - N[10] * m2 - N[9] * m1
        # Match moments 0,1,2,4 at the rational midpoints, then verify at the roots.
        target = Mat([[0], [m1], [m2], [m4]])
        V = Mat([[t[j] ** i for j in I] for i in E])
        for k in range(9):
            c = {j: Q(1 if l < k else -1, 10**14) for l, j in enumerate(other)}
            rhs = target - Mat([[sum(c[j] * t[j] ** i for j in other)] for i in E])
            block = V.inv() * rhs
            c.update({j: block[l, 0] for l, j in enumerate(I)})
            G = sum(c[j] * (N // (X - t[j])) for j in range(12))
            # Floor only free coefficients to keep the exact matrices small.
            for i in W:
                G[i] = Q((G[i] * 10**21).floor(), 10**21)
            assert G.degree() == 10
            assert G[10] == m1 and G[9] == m2 and G[7] == -P[7]
            M = P + G
            assert all(M[j] == 0 for j in [14, 13, 12, 11, 10, 9, 7])
            assert (N**2 % M)[15] == 0
            bound = sum(i * abs(G[i]) * 7 ** (i - 1) for i in range(1, 11))
            for j, (a, b) in enumerate(intervals):
                assert abs(G(t[j])) > bound * (b - a)
                assert G(t[j]) * c[j] * (-1) ** (11 - j) > 0
            d0 = sum(1 if c[j] > 0 else -1 for j in range(12))
            assert d0 == 2 * k - 8 - h0
            vals = [((X**i * M) % N)[11] for i in range(9)]
            A = Mat([[vals[i + j] for i in E] for j in E])
            assert signature(A) == (-h0, 0)
            out, flag = test(M, N, L, d0)
            if common is None:
                common = flag
            assert flag == common
            pairs.add((h0, 2 * k - 8))
            assert out == (2 * k - 8, h0, 0)
            print(f"sig H = {h0:2}, sig J = {2 * k - 8:2}, d = {d0:3}")

    assert pairs == {(h, j) for h in (-2, 0, 2) for j in range(-8, 9, 2)}
    print("27 regular A sources, common flag, all admissible signatures verified")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    examples()
