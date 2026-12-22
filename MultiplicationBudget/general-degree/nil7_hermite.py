"""Rational reconstruction and Hermite forms for the six candidate-position counts."""

from flint import fmpq as Q
from flint import fmpq_mat as Mat
from flint import fmpq_poly as Poly

t = Poly([0, 1])
G = t**5 - t**4 + t**3 / 2 + t / 16 - Q(1, 32)
F, R = divmod(t**11, G)
assert R.degree() <= 3
r, s = R[3], R[2]
h = Q(-1, 3)


def first_layers():
    # Match the product directly, including the coefficients of both factors.
    cols = [t**i * G for i in range(6)] + [t**i * F for i in range(4)] + [r * t]
    A = Mat(
        [[v[n] for v in cols] for n in range(1, 11)]
        + [[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -2]]
    )
    assert abs(A.det()) == Q(917, 131072)

    def solve(rhs, last, lead):
        b = Mat(11, 1, [rhs[i] for i in range(1, 11)] + [last])
        q = A.solve(b).entries()
        return Poly(q[:6]), Poly(q[6:10]) + lead, q[10]

    e = Q(2, 3) * t**4
    f1, g1, j = solve(-e * F - r * h * t * t - s * t, Q(2, 3), e)
    f2, g2, k = solve(-f1 * g1, h * h, 0)
    assert (f1 * G + g1 * F + r * (h * t * t + j * t) + s * t).degree() <= 0
    assert (f2 * G + g2 * F + f1 * g1 + r * k * t).degree() <= 0
    z = [t**i * G for i in range(5)] + [t**i * F for i in range(4)]
    z += [f1 * g2 + f2 * g1, 2 * f1 * g1 - r * t / 3 + 7 * s / 3, Poly([r])]
    B = Mat(
        [[v[n] for v in z] for n in range(10)]
        + [
            [0] * 8 + [1, 0, Q(-4, 3), 0],
            [0, 0, 0, 1, 0, 0, 0, 0, -1, 2 * k / 3, 4 * j / 3, -2],
        ]
    )
    assert B.det() == Q(-11707147403468403145274499135971, 42295370196570362615955456)
    print("Undivided lower block", A.det(), "top block", B.det())
    return f1, g1, j, f2, g2, k


def samples(data, A, C, u, y):
    f1, g1, j, f2, g2, k = data
    # Work at k_gate=1 and n_gate=0 in the original product block.
    # The lower two matching errors do not involve the third layer.
    p = A * u + C
    D = u * u - 4 * p
    assert D
    T1 = h * t * t + j * t
    T2 = k * t
    U0 = F + (u - 1) * G
    U1 = f1 + (u - 1) * g1
    U2 = f2 + (u - 1) * g2
    L0 = 2 * t**3 + u * t * t + (U0[4] - p) * t
    N0 = t * t + y * t
    rest = U0 - (L0 * L0 - D * N0 * N0) / 4
    assert rest.degree() <= 3
    p3, p2 = rest[3], rest[2]
    # Determine each lower pair successively from coefficients 3 and 2.
    L1 = 2 * T1 + u * t
    N1 = t
    V1 = U1 - (L0 * L1 - D * N0 * N1) / 2 - p3 * T1 - p2 * t
    assert V1.degree() <= 3
    L1 += V1[3]
    N1 += (u * V1[3] - 2 * V1[2]) / D
    V1 = U1 - (L0 * L1 - D * N0 * N1) / 2 - p3 * T1 - p2 * t
    assert V1.degree() <= 1
    L2 = 2 * T2
    V2 = U2 - (2 * L0 * L2 + L1 * L1 - D * N1 * N1) / 4 - p3 * T2
    assert V2.degree() <= 3
    L2 += V2[3]
    N2 = (u * V2[3] - 2 * V2[2]) / D
    V2 = U2 - (2 * L0 * L2 + L1 * L1 - D * (2 * N0 * N2 + N1 * N1)) / 4 - p3 * T2
    assert V2.degree() <= 1
    return V1[1], V2[1]


def interpolate(pairs):
    f = Poly([])
    step = Poly([1])
    for a, v in pairs:
        f += step * ((v - f(a)) / step(a))
        step *= t - a
    return f


def signature(M):
    # Change basis if every diagonal entry is zero, then eliminate by congruence.
    n = M.nrows()
    assert M == M.transpose() and M.det()
    answer = 0
    while n:
        if not M[0, 0]:
            j = next(i for i in range(1, n) if M[i, 0])
            for sign in (-1, 1):
                B = Mat([[int(i == k) for k in range(n)] for i in range(n)])
                B[j, 0] = sign
                N = B.transpose() * M * B
                if N[0, 0]:
                    M = N
                    break
        assert M[0, 0]
        answer += 1 if M[0, 0] > 0 else -1
        n -= 1
        M = Mat(
            n,
            n,
            [
                M[i, j] - M[i, 0] * M[0, j] / M[0, 0]
                for i in range(1, n + 1)
                for j in range(1, n + 1)
            ],
        )
    return answer


def count(data, A, C):
    res = []
    slope = []
    for i in range(8, 17):
        # The centered y coordinate equals y+1+A.
        vals = [samples(data, A, C, Q(i), Q(k) - 1 - A) for k in [-1, 0, 1, 2]]
        (fm, qm), (f0, q0), (fp, qp), (fz, qz) = vals
        f1 = (fp - fm) / 2
        f2 = (fp + fm) / 2 - f0
        q1 = qp - q0
        assert qm == q0 - q1 and qz == q0 + 2 * q1 and fz == f0 + 2 * f1 + 4 * f2
        assert f2 == Q(-11, 12) * (i * i - 4 * (A * i + C))
        res.append((Q(i), f0 * q1 * q1 - f1 * q1 * q0 + f2 * q0 * q0))
        slope.append((Q(i), q1))
    p = interpolate(res)
    q = interpolate(slope)
    assert p.degree() == 5 and q.degree() <= 2
    D = t * t - 4 * (A * t + C)
    assert all(p.gcd(z).degree() == 0 for z in (p.derivative(), D, q))
    companion = Mat([[(t ** (i + 1) % p)[j] for i in range(5)] for j in range(5)])
    power = Mat([[int(i == j) for i in range(5)] for j in range(5)])
    trace = []
    for _ in range(11):
        trace.append(sum(power[i, i] for i in range(5)))
        power *= companion

    def sig(b):
        return signature(
            Mat(
                [
                    [sum(b[k] * trace[i + j + k] for k in range(3)) for i in range(5)]
                    for j in range(5)
                ]
            )
        )

    real = sig(Poly([1]))
    split = sig(D)
    assert (real + split) % 2 == 0
    return real, split, (real + split) // 2


def run():
    if not __debug__:
        raise RuntimeError("enable assertions")
    data = first_layers()
    for ii, (a, c) in enumerate(((1, 0), (2, 1), (-4, -1), (1, -1), (-1, 0), (0, 0))):
        A, C = Q(a, 2), Q(c, 2)
        n, s, v = count(data, A, C)
        print("A,C", A, C, "signatures", n, s, "positive", v)
        assert n == [1, 3, 3, 3, 5, 5][ii] and v == ii
    print("PASS")


if __name__ == "__main__":
    run()
