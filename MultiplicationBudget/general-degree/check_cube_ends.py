"""Rational and modular checks for CUBE-ENDS-44.md.

Ordinary coefficients use increasing powers. The only root used is
a monic series cube root with rational coefficients at infinity.
"""

from flint import fmpq as Q
from flint import fmpq_poly as Poly
from flint import nmod_mat

if not __debug__:
    raise RuntimeError("enable assertions")

X = Poly([0, 1])
PRIME = 65521
SAMPLE = [2, -1, 3, -2, 5, 1, -3, 4, 2, 1, -1, 2, 1, -2, 5, 3, 4, 2, -4, 3, 1, 4, 3, 2]


def res(p, q):
    return (p % q)[q.degree() - 1] / q[q.degree()]


def row(p, q, i):
    if i >= 0:
        return (p // q)[i]
    return res(p * X ** (-i - 1), q)


def reverse(p, d):
    return Poly([p[d - j] for j in range(d + 1)])


def cube(Y, R):
    # Reverse, then make each new coefficient of R M^3 agree with Y.
    n = 22
    V = reverse(R, 8)
    U = Poly([1])
    for i in range(1, n + 1):
        U[i] = (Y[44 - i] - (V * U**3)[i]) / 3
    N = reverse(U, n)
    assert (Y * X ** (3 * (n - 12)) - R * N**3).degree() < 44 + 3 * (n - 12) - n
    return N, X ** (n - 12)


def chart(values, mode, verify=False):
    (
        d,
        e,
        U,
        D,
        h,
        o4,
        o2,
        o1,
        a,
        b,
        mu,
        c,
        p4,
        p2,
        p1,
        p0,
        t,
        x,
        A8,
        A4,
        A2,
        A1,
        A0,
        special,
    ) = map(Q, values)
    if mode == 1:
        r, z = special, Q(0)
    else:
        r, z = (D * a + U * b) / h, special if mode == 2 else Q(0)
    u, v5 = U + 2 * d, D + 2 * e
    w3 = h + u * e + v5 * d - 2 * d * e
    L = X**4 + d * X**2 + e * X
    H = X**8 + u * X**6 + v5 * X**5 + o4 * X**4 + w3 * X**3 + o2 * X**2 + o1 * X
    psi = L + U * X**2 + D * X
    W = L + c
    S = H + r * psi - a * X**2 - b * X + mu
    P = H * L + (r + c) * H + p4 * X**4 + p2 * X**2 + p1 * X + p0
    K0 = P - S * W
    chi = r * h - D * a - U * b
    y = -(t * chi + x * b + z * res(K0**2, S)) / a
    v = t * L + x * X**2 + y * X
    A = A8 * S + A4 * X**4 + A2 * X**2 + A1 * X + A0
    Z = z * P + v
    G = S * P + Z
    F = P**2 + (P * Z) // S + A
    Y = F * G + 3 * X**19 + X**15 - 7 * X**13 + 2 * X**3 + 4
    if not verify:
        return Y
    assert Y[43] == 0 and Y[44] == 1
    assert res(G, H) == res(F, H) == res(P * Z, S) == 0
    C = F * S - G * P
    assert C.degree() <= 16 and res(C, S) == 0 and C // S == A
    assert res(L * K0, S) == res(P**2, H * S) == chi
    assert res(H, L) == h
    assert P == Y * S // G**2 and P == F * S // G
    R = S + 2 * z
    M, den = cube(Y, R)
    assert M // den == P
    assert all(row(M, den, i) == 0 for i in (-1, -2, -3, -5))
    K = P - R * W
    assert K[6] == a and K[5] == b and (K[3] - d * b - e * a) / h == r
    assert H == R - R[0] - r * psi + a * X**2 + b * X
    Delta = Y - R * P**3
    assert Delta.degree() <= 28 and Delta[27] == 0
    assert res(Delta, P**2) == A8 * h
    sharp = Delta // P**2 - A8 * psi
    raw = sharp - z * z * L
    assert raw - raw[0] == 2 * v
    J = res(K**2, R)
    B = res(K * sharp, R)
    assert not z * chi and 2 * z * J + B == 0
    assert J and h
    assert bool(chi) == (mode == 1) and bool(z) == (mode == 2)
    assert B == Q(3, 2) * res((M - den * R * (W + r)) ** 2, den**2)
    assert J == res(M**2, den**2 * R)
    assert chi == res(M * L, R * den)
    # Shift the factors and then change both gauge coordinates.
    s, j, q = Q(5), Q(-2), Q(3)
    for phi in (s, -s):
        GG = G + phi * S
        FF = F - phi * P + phi**2
        assert Y // GG == FF
        assert (FF * S) // GG == P - 2 * phi
        assert FF * GG == F * G + phi * C + phi**2 * Z + phi**3 * S
        SS = S + q / phi
        PP = P + 2 * j + q / phi * W
        Gb = G - j * S - (phi + j) * q / phi
        Fb = F + j * P + j**2 + (phi + j) * q / phi * W
        assert Gb + (phi + j) * SS == GG
        assert Fb - (phi + j) * PP + (phi + j) ** 2 == FF
        assert PP == (Y * SS) // (Gb**2)
        assert (
            Gb - SS * PP
            == Z
            - 3 * j * S
            - (phi + 3 * j) * q / phi
            - (P + S * W) * q / phi
            - W * (q / phi) ** 2
        )
    return Y


def residue(x):
    return (int(x.p) * pow(int(x.q), -1, PRIME)) % PRIME


def verify(mode):
    # At the node there is one fewer free coordinate.
    n = 24 if mode in (1, 2) else 23
    Y = chart(SAMPLE, mode, True)
    cols = []
    for j in range(n):
        a = SAMPLE.copy()
        a[j] += PRIME
        Z = chart(a, mode)
        # Rational denominators are units. This difference divided by p
        # gives the exact derivative modulo p, with no numerical step.
        cols.append([residue((Z[i] - Y[i]) / PRIME) for i in range(20, 43)])
    A = nmod_mat(cols, PRIME).transpose()
    assert A.rank() == 23
    for omitted in range(n) if n == 24 else [n]:
        selected = cols[:omitted] + cols[omitted + 1 :]
        d = int(nmod_mat(selected, PRIME).det())
        if d:
            break
    assert d
    print(
        "branch",
        ("node", "I", "II")[mode],
        "high rank",
        A.rank(),
        "omitted",
        omitted if n == 24 else "none",
        "sample minor",
        d,
    )


if __name__ == "__main__":
    for mode in (1, 2, 0):
        verify(mode)
    print("Laurent reconstruction, two shift signs and variational identities passed")
