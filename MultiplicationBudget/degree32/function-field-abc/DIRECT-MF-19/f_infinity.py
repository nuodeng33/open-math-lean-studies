"""Exact finite-field witnesses for F-INFINITY.md. Run python -B f_infinity.py.

Source order: q,d,f,j,U,V,g,n1,n2,r,s,z0,...,z6,tau,S8.
H=(S14,...,S9,S7) is zero only for the specializations below.
No external libraries or numerical root-finding.
"""

if not __debug__:
    raise RuntimeError("Keep assertions enabled")

P = 1009
assert all(P % i for i in range(2, 32))
I = (3, *range(5, 15))
W = (*range(7), 8)
OUT = (*I, 15, *range(16, 23), 24)


def plus(a, b, t=1):
    return [(x + t * y) % P for x, y in zip(a, b, strict=True)]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def transpose(a):
    return list(map(list, zip(*a, strict=True)))


class Jet:
    """Value, gradient, and directional derivatives of both, over F_P."""

    def __init__(self, x, grad=None, slope=0, mixed=None):
        self.x = x % P
        self.grad = grad or [0] * 20
        self.slope = slope % P
        self.mixed = mixed or [0] * 20

    def __add__(a, b):
        if not isinstance(b, Jet):
            return Jet(a.x + b, a.grad, a.slope, a.mixed)
        return Jet(a.x + b.x, plus(a.grad, b.grad), a.slope + b.slope,
                   plus(a.mixed, b.mixed))

    __radd__ = __add__

    def __neg__(a):
        return a * -1

    def __sub__(a, b):
        return a + (-b)

    def __rsub__(a, b):
        return -a + b

    def __mul__(a, b):
        if not isinstance(b, Jet):
            return Jet(a.x * b, [v * b % P for v in a.grad], a.slope * b,
                       [v * b % P for v in a.mixed])
        grad = [(x * b.x + a.x * y) % P for x, y in zip(a.grad, b.grad)]
        mixed = [
            (x * b.x + a.x * y + u * b.slope + a.slope * v) % P
            for x, y, u, v in zip(a.mixed, b.mixed, a.grad, b.grad)
        ]
        return Jet(a.x * b.x, grad, a.slope * b.x + a.x * b.slope, mixed)

    __rmul__ = __mul__

    def reciprocal(a):
        b = pow(a.x, -1, P)
        c = -(b * b) % P
        return Jet(
            b, [x * c % P for x in a.grad], a.slope * c,
            [(x * c + 2 * y * a.slope * b**3) % P
             for x, y in zip(a.mixed, a.grad)],
        )

    def __truediv__(a, b):
        return a * (b.reciprocal() if isinstance(b, Jet) else pow(b, -1, P))


def square(v, i):
    return sum((x * v[i - j] for j, x in v.items() if i - j in v), Jet(0))


def chart(src, direction=(0,) * 20):
    variables = [
        Jet(x, [int(i == j) for j in range(20)], w)
        for i, (x, w) in enumerate(zip(src, direction, strict=True))
    ]
    q, d, f, j, u, v, g, n1, n2, r, s, *tail = variables
    z, tau, s8 = tail[:7], tail[7], tail[8]
    S = {**dict(enumerate(z)), 8: s8, 16: 1}
    K = q * q
    N = {12: q, 10: q * d, 9: q * f, 8: j, 7: 2 * q * d * f,
         6: u, 5: v, 4: g, 2: n2, 1: n1}
    N[3] = (-tau - square(N, 15)) / (2 * q)
    p = u - q * (f * f - d * d * d) - 2 * d * j
    w = v - q * d * d * f - 2 * f * j
    h = N[3] - q * (f * f * f - 2 * d * d * d * f) - 6 * d * f * j
    k = h - 3 * f * p - 3 * d * w
    D = {8: 2 * p * w, 6: 4 * p * w * d + p * k, 5: 4 * p * w * f + w * k,
         3: 12 * p * w * d * f + h * k}
    M = S.copy()
    for i in W:
        M[i] = M.get(i, 0) + square(N, i + 16) / 2
    M[0] -= K * K / 8 + K * s8 / 2

    def output(i):
        return square(M, i) - square(N, i) + r * N.get(i, 0) + s * D.get(i, 0)

    Y = {i: output(i) for i in OUT}
    assert Y[15].x == (tau + square(S, 15)).x
    assert all((output(i) - square(S, i)).x == 0 for i in range(16, 33))
    F = z + [Y[i] - square(S, i) for i in I]
    return F, [Y[i] for i in OUT], (p, w, k)


def eliminate(mat):
    out = [[x % P for x in row] for row in mat]
    pivots = []
    determinant = 1
    for j in range(len(out[0])):
        r = len(pivots)
        if r == len(out):
            break
        i = next((a for a in range(r, len(out)) if out[a][j]), None)
        if i is None:
            continue
        if i != r:
            out[r], out[i] = out[i], out[r]
            determinant = -determinant
        v = out[r][j]
        determinant = determinant * v % P
        inv = pow(v, -1, P)
        out[r] = [x * inv % P for x in out[r]]
        for a, row in enumerate(out):
            if a != r and row[j]:
                out[a] = plus(row, out[r], -row[j])
        pivots.append(j)
    return out, pivots, determinant % P


def kernel(mat):
    out, pivots, _ = eliminate(mat)
    n = len(out[0])
    assert len(pivots) == n - 1
    j = next(i for i in range(n) if i not in pivots)
    v = [int(k == j) for k in range(n)]
    for i, h in enumerate(pivots):
        v[h] = -out[i][j] % P
    assert not any(dot(r, v) % P for r in mat)
    return v


def det(mat):
    _, pivots, d = eliminate(mat)
    return d if len(pivots) == len(mat) else 0


# Polynomials in increasing coefficient order, with [] as zero.
def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            c[i + j] = (c[i + j] + u * v) % P
    return trim(c)


def rem(a, b):
    a = list(a)
    while len(a) >= len(b):
        q = a[-1] * pow(b[-1], -1, P) % P
        for i, c in enumerate(reversed(b), 1):
            a[-i] = (a[-i] - q * c) % P
        trim(a)
    return a


def gcd(a, b):
    while b:
        a, b = b, rem(a, b)
    return [v * pow(a[-1], -1, P) % P for v in a]


def frobenius(x, f):
    n, a = P, [1]
    while n:
        if n % 2:
            a = rem(mul(a, x), f)
        n //= 2
        x = rem(mul(x, x), f)
    return a


def check_irreducible(f):
    # The only maximal proper divisor of 8 under divisibility is 4.
    assert len(f) == 9
    x = [0, 1]
    for i in range(1, 9):
        x = frobenius(x, f)
        if i == 4:
            diff = x + [0] * (8 - len(x))
            diff[1] = (diff[1] - 1) % P
            assert gcd(f, trim(diff)) == [1]
    assert x == [0, 1]


def interpolate(values, bound):
    v = list(values)
    a = [0] * (bound + 1)
    b = [1]
    for j in range(bound + 1):
        for i, c in enumerate(b):
            a[i] = (a[i] + c * v[0]) % P
        v = [(y - x) % P for x, y in zip(v, v[1:])]
        b = [k * pow(j + 1, -1, P) % P for k in mul(b, [-j, 1])]
    assert not any(v)
    return trim(a)


# Two line witnesses per wall. The ten steps are n_j, r, s, z0,...,z6.
# Each last row is the specialized Jacobian polynomial.
LINES = [
    (
        [200, 393, 382, 211, 126, 942, 633, 986, 410, 142, 362, 237, 170, 565, 898, 57, 213, 919, 692, 0],
        [30, 588, 523, 578, 487, 638, 333, 176, 93, 647],
        [172, 427, 136, 119, 451, 680, 683, 99, 221],
    ),
    (
        [203, 427, 124, 290, 289, 745, 402, 480, 994, 674, 806, 321, 180, 465, 433, 985, 147, 177, 319, 0],
        [715, 191, 218, 597, 743, 269, 262, 186, 431, 553],
        [581, 820, 459, 738, 867, 564, 723, 718, 71],
    ),
    (
        [52, 852, 131, 855, 161, 301, 718, 876, 761, 48, 748, 73, 811, 593, 274, 237, 751, 855, 1005, 0],
        [298, 930, 713, 250, 60, 769, 321, 690, 367, 322],
        [572, 12, 300, 491, 129, 537, 822, 601, 554],
    ),
    (
        [49, 743, 582, 865, 648, 97, 133, 864, 274, 107, 190, 111, 164, 884, 944, 902, 738, 972, 706, 0],
        [826, 404, 294, 714, 196, 688, 516, 827, 240, 389],
        [995, 45, 645, 907, 193, 903, 698, 739, 419],
    ),
    (
        [6, 485, 663, 735, 919, 700, 384, 572, 46, 166, 168, 881, 928, 105, 780, 967, 348, 354, 124, 0],
        [152, 678, 578, 45, 873, 484, 198, 670, 172, 157],
        [819, 953, 149, 9, 424, 757, 106, 294, 202],
    ),
    (
        [507, 65, 299, 718, 271, 217, 406, 226, 286, 568, 724, 864, 559, 339, 320, 212, 635, 213, 464, 0],
        [699, 488, 822, 34, 35, 1, 359, 794, 464, 476],
        [273, 727, 836, 338, 221, 923, 883, 615, 852],
    ),
]

# Points on the dominant critical component with derivative in r nonzero.
CRITICAL = [
    [103, 232, 275, 808, 518, 927, 516, 977, 180, 94, 607, 958, 91, 585, 864, 926, 951, 557, 196, 0],
    [85, 4, 882, 637, 530, 470, 527, 834, 177, 226, 542, 372, 728, 674, 99, 528, 768, 334, 317, 0],
    [208, 851, 542, 341, 875, 477, 33, 555, 912, 264, 739, 361, 337, 520, 706, 814, 134, 905, 226, 0],
]


def check_wall(src, which):
    F, Y, marks = chart(src)
    assert src[0] and src[18]
    assert [i for i, z in enumerate(marks) if z.x == 0] == [which]
    return F, Y, marks[which].grad


def check_line(which, col, line):
    src, values, expected = line
    step = [0] * 20
    step[col] = values[0]
    step[9:18] = values[1:]
    dets = []
    for i in range(10):
        F, _, _ = check_wall(plus(src, step, i), which)
        dets.append(det([out.grad[:18] for out in F]))
    f = interpolate(dets, 8)
    assert f == expected
    check_irreducible(f)
    print(f"F{which}, n{col - 6} pencil, irreducible degree 8", f)


def conormals(src, which):
    F, Y, dt = check_wall(src, which)
    assert not det([out.grad[:18] for out in F])
    jac = [out.grad for out in Y]
    u = kernel(jac)
    mu = kernel(transpose(jac))
    mu = [v * pow(mu[0], -1, P) % P for v in mu]
    jets = chart(src, u)[1]
    assert all(out.slope == 0 for out in jets)
    curvature = dot(mu, jets).mixed
    # dt(u) != 0, the critical equation varies with r, and the fold is simple.
    assert dot(dt, u) % P and curvature[9] and dot(curvature, u) % P
    c = dot(curvature, u) * pow(dot(dt, u), -1, P) % P
    rhs = plus(curvature, dt, -c)
    augmented = [row[1:] + [x] for row, x in zip(transpose(jac), rhs)]
    sol, pivots, _ = eliminate(augmented)
    assert pivots == list(range(19))
    nu = [0] + [row[-1] for row in sol[:19]]
    assert any(nu)
    assert [dot(nu, row) % P for row in transpose(jac)] == rhs
    return [out.x for out in Y], mu, nu, curvature[9]


def dual_values(src, y, lam):
    # Here S_* = X^16. The center for the matrix is S_*, so Cramer
    # recovers the low coefficients of M. Subtract S to obtain h.
    m = dict(zip(OUT, lam, strict=True))
    hankel = [[m.get(i + j, 0) for j in W] for i in W]
    b = [m.get(16 + i, 0) for i in W]
    d = det(hankel)
    Z = {**dict(enumerate(src[11:18])), 8: src[19]}
    h = {}
    for j, i in enumerate(W):
        replaced = [row[:j] + [-t] + row[j + 1:] for row, t in zip(hankel, b)]
        h[i] = (det(replaced) - d * Z[i]) % P
    det9 = det([[-dot(lam, y)] + b] + [[c] + row for c, row in zip(b, hankel)])
    quad = (2 * h[8] * h[3] - 3 * h[6] * h[5]) % P
    return det9, quad, d


def check_critical(which, src):
    y, mu, nu, dr = conormals(src, which)
    values = [dual_values(src, y, plus(mu, nu, t)) for t in range(19)]
    a, b, d = [interpolate(row, n) for row, n in zip(transpose(values), (9, 16, 8))]
    assert len(a) == 10 and len(b) == 17 and d[0] != 0
    assert gcd(a, b) == [0, 0, 1]
    print(f"F{which}, derivative in r {dr}, Hankel determinant {d[0]}, "
          "degrees 9 and 16, gcd = t^2")


if __name__ == "__main__":
    for index, line in enumerate(LINES):
        check_line(index // 2, 7 + index % 2, line)
    for index, src in enumerate(CRITICAL):
        check_critical(index, src)
