"""The Q0 and Q1 specializations in Q-INFINITY.md. Use python -B q_infinity.py.

Source order: t,Q,b (or e),j,U,V,g,N3,n1,n2,r,s,z0,...,z6,S8.
As in the F test, the seven high coefficients in H are zero.
"""

from f_infinity import (
    I, OUT, P, W, Jet, det, dot, dual_values, eliminate, frobenius,
    gcd, interpolate, kernel, mul, plus, square, transpose, trim,
)

if not __debug__:
    raise RuntimeError("Keep assertions enabled")


def qchart(src, which, direction=(0,) * 20):
    variables = [
        Jet(x, [int(i == j) for j in range(20)], w)
        for i, (x, w) in enumerate(zip(src, direction, strict=True))
    ]
    t, Q, coef, j, U, V, g, n3, n1, n2, r, s, *tail = variables
    z, s8 = tail[:7], tail[7]
    S = {**dict(enumerate(z)), 8: s8, 16: 1}
    q = t * Q
    K = q * q
    if which == 0:
        b = coef
        p = t * t * U - t * t * t * Q * b * b - Q + 2 * t * j
        w = t * V + Q * b + 2 * t * j * b
        R = t * t * n3 + t * t * t * Q * b * b * b + 2 * Q * b - 6 * t * j * b
        a = R + 3 * b * p + 3 * w
        D = {8: 2 * t * p * w, 6: p * (a - 4 * w),
             5: t * w * (a - 4 * b * p), 3: 12 * b * p * w + R * a}
        assert D[6].x
    else:
        B = -V / (2 * Q) + t * coef
        b = t * B
        p = t * t * U - t * t * t * Q * b * b - Q + 2 * t * j
        w = V + Q * B + 2 * t * j * B
        R = t * n3 + t * t * Q * b * b * b + 2 * Q * B - 6 * t * j * B
        a = R + 3 * B * p + 3 * w
        c = n3 - 2 * Q * coef - 2 * j * B + 3 * t * U * B - 2 * t * t * t * t * Q * B * B * B
        D = {8: 2 * p * w, 6: p * c, 5: t * w * (a - 4 * B * p),
             3: 12 * B * p * w + R * a}
        assert D[8].x
    N = {12: q, 10: -Q, 9: -q * b, 8: j, 7: 2 * Q * b, 6: U, 5: V,
         4: g, 3: n3, 2: n2, 1: n1}
    M = S.copy()
    for i in W:
        M[i] = M.get(i, 0) + square(N, i + 16) / 2
    M[0] -= K * K / 8 + K * s8 / 2

    def output(i):
        return square(M, i) - square(N, i) + r * N.get(i, 0) + s * D.get(i, 0)

    Y = {i: output(i) for i in OUT}
    assert not t.x and Q.x and (Y[15] - square(S, 15)).x
    assert all((output(i) - square(S, i)).x == 0 for i in range(16, 33))
    F = z + [Y[i] - square(S, i) for i in I] + [Y[15] - square(S, 15)]
    return F, [Y[i] for i in OUT], t.grad


# Start, ten steps (n1,r,s,z0,...,z6), coefficients of J or J/s.
LINES = [
    (
        [0, 829, 881, 758, 516, 80, 138, 598, 687, 903, 233, 717, 175, 613, 527, 513, 800, 431, 801, 0],
        [614, 449, 722, 716, 548, 347, 535, 14, 409, 587],
        [87, 55, 881, 979, 801, 193, 824],
    ),
    (
        [0, 38, 195, 600, 214, 817, 366, 491, 521, 906, 612, 319, 865, 158, 864, 568, 327, 654, 468, 0],
        [272, 854, 534, 807, 503, 871, 11, 575, 681, 390],
        [171, 892, 192, 444, 712, 889],
    ),
]

CRITICAL = [
    [0, 259, 491, 413, 73, 26, 433, 897, 335, 567, 471, 448, 437, 542, 921, 792, 160, 583, 54, 0],
    [0, 45, 84, 602, 473, 490, 834, 139, 249, 544, 279, 828, 213, 872, 111, 454, 756, 497, 943, 0],
]


def check_line(which, line):
    src, values, expected = line
    step = [0] * 20
    step[8] = values[0]
    step[10:19] = values[1:]
    dets = []
    for i in range(8):
        F, _, _ = qchart(plus(src, step, i), which)
        dets.append(det([out.grad[:19] for out in F]))
    assert interpolate(dets, 6) == (mul(expected, [src[11], step[11]]) if which else expected)
    assert len(expected) == 7 - which
    n = len(expected) - 1
    x = [0, 1]
    for i in range(1, n + 1):
        x = frobenius(x, expected)
        if 2 * i <= n:
            diff = x + [0] * (n - len(x))
            diff[1] = (diff[1] - 1) % P
            assert gcd(expected, trim(diff)) == [1]
    assert x == [0, 1]
    print(f"Q{which}, irreducible degree {n}", expected)


def conormals(src, which):
    F, Y, dt = qchart(src, which)
    assert src[11] and src[19] == 0
    assert not det([out.grad[:19] for out in F])
    jac = [out.grad for out in Y]
    u = kernel(jac)
    mu = kernel(transpose(jac))
    mu = [v * pow(mu[0], -1, P) % P for v in mu]
    jets = qchart(src, which, u)[1]
    assert all(out.slope == 0 for out in jets)
    curvature = dot(mu, jets).mixed
    # dt(u) != 0, the critical equation varies with r, and the fold is simple.
    assert dot(dt, u) % P and curvature[10] and dot(curvature, u) % P
    c = dot(curvature, u) * pow(dot(dt, u), -1, P) % P
    rhs = plus(curvature, dt, -c)
    augmented = [row[1:] + [x] for row, x in zip(transpose(jac), rhs)]
    sol, pivots, _ = eliminate(augmented)
    assert pivots == list(range(19))
    nu = [0] + [row[-1] for row in sol[:19]]
    assert any(nu)
    assert [dot(nu, row) % P for row in transpose(jac)] == rhs
    return [out.x for out in Y], mu, nu, curvature[10]


def check_critical(which, src):
    y, mu, nu, dr = conormals(src, which)
    # dual_values reads S0,...,S6 at offsets 11..17 and S8 at the end.
    shifted = [0] * 11 + src[12:19] + [0, src[19]]
    values = [dual_values(shifted, y, plus(mu, nu, t)) for t in range(19)]
    a, b, d = [interpolate(row, n) for row, n in zip(transpose(values), (9, 16, 8))]
    assert len(a) == 10 and len(b) == 17 and d[0] != 0
    assert gcd(a, b) == [0, 0, 1]
    print(f"Q{which}, derivative in r {dr}, Hankel determinant {d[0]}, "
          "degrees 9 and 16, gcd = t^2")


if __name__ == "__main__":
    for i in range(2):
        check_line(i, LINES[i])
        check_critical(i, CRITICAL[i])
