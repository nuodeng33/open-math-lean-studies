"""Exact checks of the matching identities in SURFACE-32.md.

Synthetic profiles obey the degree and residue conditions. They are not
presented as actual common boundary points. Only the identities are tested.
"""

from itertools import product
from random import Random

from flint import fmpq as Q
from flint import fmpq_mat as mat

from a_pressure6 import HROWS, LOW, RROWS, UROWS, X, part

if not __debug__:
    raise RuntimeError("enable assertions")
r = Random(1884)


def rand():
    return Q(r.randint(-7, 7), r.randint(1, 5))


def unit(i, n):
    return [Q(j == i) for j in range(n)]


def matrix_rows(A):
    return [[A[i, j] for j in range(A.ncols())] for i in range(A.nrows())]


def nullbasis(A):
    B, rank = A.rref()
    pivots = [next(j for j in range(B.ncols()) if B[i, j]) for i in range(rank)]
    for j in range(B.ncols()):
        if j in pivots:
            continue
        v = unit(j, B.ncols())
        for i, k in enumerate(pivots):
            v[k] = -B[i, j]
        assert A * mat([v]).transpose() == mat(A.nrows(), 1)
        yield v


def poly_rows(p, rows):
    return [p[j] for j in rows]


def rp(rows):
    return part([rand() for _ in rows], rows)


def data(d, q, eps, S0, large):
    nu = q * X**d + rp([j for j in [10, 9, 8, 7, 6, 5, 3] if j < d])
    if d == 12:
        nu += large * X**9
    nu += X ** (15 - d) * (-eps - (nu * nu % S0)[15]) / (2 * q)
    assert nu.degree() == d and (nu * nu % S0)[15] == -eps
    n = nu + rp(LOW)
    h = eps * (nu**2 // S0) / 2
    h += rand() - h[0]
    q12 = n[12]
    assert h[8] == eps * q12**2 / 2 and not h[7]
    for high, low, slot in [(14, 6, 10), (13, 5, 9)]:
        assert h[low] == eps * (2 * q12 * n[slot] - S0[high] * q12**2) / 2
    S = S0 + rp(UROWS)
    t = eps * (1 + rand() ** 2)
    D = X**8 + rp([6, 5, 3])

    def dz(v, check=False):
        du, dt, b, J, w = (
            part(v[:7], UROWS),
            v[7],
            part(v[8:11], LOW),
            v[11] * nu + v[12] * D,
            v[13],
        )
        z = 2 * h * du + dt * h * h - 2 * eps * n * b + J + 2 * w * (S + t * h)
        assert z.degree() <= 16 and not z[15]
        if check:

            def shifted(s):
                H = h + s * w
                return (
                    2 * (S + s * du) * H
                    + (t + s * dt) * H * H
                    - eps * (n + s * b) ** 2
                    + s * J
                )

            quadratic = 2 * w * (du + dt * h) - eps * b * b
            for s in (Q(1, 3), Q(-2)):
                assert (
                    shifted(s) - shifted(0) - s * z - s * s * quadratic
                ).degree() <= 0
        return v[:8] + poly_rows(z, RROWS)

    derivative = mat([dz(unit(i, 14), check=True) for i in range(14)]).transpose()
    mixed = [Q(i + 1, 3) for i in range(14)]
    assert (
        derivative * mat([mixed]).transpose()
        == mat([dz(mixed, check=True)]).transpose()
    )
    return n, h, derivative


def case(d1, d2, eps, regime, trial):
    S0 = X**16 + rp(HROWS)
    # The q argument of data is the coefficient at degree d, which can drop below 12.
    q1 = Q(1, 10**trial)
    q2 = 1 + rand() ** 2 if regime else Q(2, 10 ** (trial + 1))
    n1, h1, A = data(d1, q1, eps, S0, 10**trial)
    n2, h2, B = data(d2, q2, eps, S0, 0)
    a1, a2 = h1[8], h2[8]
    m1 = rp([8, 6, 5, 3])
    m2 = -m1 + (rp([8, 6, 5, 3]) / 10**trial)
    if trial == 1:
        m1 -= m1[3] * X**3

    def pairing(m, p):
        return sum(m[j] * p[j] for j in (8, 6, 5, 3))

    match = [a + b for a, b in zip(matrix_rows(A), matrix_rows(-B), strict=True)]
    if regime:
        match += [unit(13, 14) + [-q for q in unit(13, 14)]]
        match += [unit(i, 14) * 2 for i in (8, 9)]
        match += [
            [
                m1[5] * x + m1[3] * y
                for x, y in zip(unit(8, 28), unit(9, 28), strict=True)
            ]
        ]
    else:
        match += [unit(i, 28) for i in (8, 9, 22, 23)]
    # Two generic restrictions stand in for the choice of 13-dimensional subspaces.
    match += [
        [rand() for _ in range(14)] + [Q(0)] * 14,
        [Q(0)] * 14 + [rand() for _ in range(14)],
    ]
    assert mat(matrix_rows(A) + [match[-2][:14]]).rank() == 14
    assert mat(matrix_rows(B) + [match[-1][14:]]).rank() == 14
    assert mat(match).rank() <= 26
    basis = list(nullbasis(mat(match)))
    assert len(basis) >= 2
    tests = list(basis)
    weights = [rand() for v in basis]
    tests.append(
        [sum(k * v[j] for k, v in zip(weights, basis, strict=True)) for j in range(28)]
    )
    zs = []
    for v in tests:
        z = (A * mat([v[:14]]).transpose()).transpose().tolist()[0]
        assert z == (B * mat([v[14:]]).transpose()).transpose().tolist()[0]
        zs.append(z)
        du = part(z[:7], UROWS)
        dt = z[7]
        dz = part(z[8:], RROWS)
        w1, w2 = v[13], v[27]
        b1 = part(v[8:11], LOW)
        b2 = part(v[22:25], LOW)
        paired = pairing(m1, b1 * b1) + pairing(m2, b2 * b2)
        if not regime:
            assert paired == 0
            for w, a in [(w1, a1), (w2, a2)]:
                assert w == dz[16] / 2 - a * du[8] - a * a * dt / 2
        else:
            x, ell, c2 = b1[4], b1[2], b2[1]
            assert w1 == w2 and b2[4] == -x and b2[2] == -ell
            assert m1[5] * x + m1[3] * ell == 0
            assert (
                2 * eps * (n1[12] + n2[12]) * x
                == 2 * (a1 - a2) * du[8] + (a1 * a1 - a2 * a2) * dt
            )
            row14 = (
                2 * a2 * du[6]
                + 2 * h2[6] * du[8]
                + 2 * a2 * h2[6] * dt
                + 2 * eps * (n2[12] * ell + n2[10] * x)
            )
            row13 = (
                2 * a2 * du[5]
                + 2 * h2[5] * du[8]
                + 2 * a2 * h2[5] * dt
                - 2 * eps * (n2[12] * c2 - n2[9] * x)
            )
            assert dz[14] - 2 * w2 * S0[14] == row14
            assert dz[13] - 2 * w2 * S0[13] == row13
            m = m1 + m2
            assert (
                paired
                == m[8] * x * x + 2 * m[6] * x * ell - 2 * (m[5] * x + m[3] * ell) * c2
            )
    assert mat(zs).rank() == len(basis)
    return len(tests)


if __name__ == "__main__":
    for regime in [0, 1]:
        cases = list(
            product(
                [8, 9, 10, 12],
                [12] if regime else [8, 9, 10, 12],
                [-1, 1],
                [regime],
                [1, 3, 6, 9],
            )
        )
        passed = sum(case(*args) for args in cases)
        label = (
            "second leading coefficient bounded below"
            if regime
            else "both leading coefficients small"
        )
        print(f"{label} | {len(cases)} pairs | {passed} matched velocities | PASS")
