"""Specialize the four d-cut walls on R14=0. Uses the original K-CURVE map."""

import runpy
from pathlib import Path

from flint import nmod_mat, nmod_poly

if not __debug__:
    raise RuntimeError("Use assertions.")

original = runpy.run_path(
    str(Path(__file__).resolve().parent.parent / "K-CURVE-15" / "check.py")
)
target = original["target"]
P = original["P"]
degrees = [3, *range(5, 31)]


def residual(y):
    s = [0] * 16 + [1]

    def square(d):
        return sum(s[i] * s[d - i] for i in range(max(0, d - 16), min(d, 16) + 1)) % P

    f = {d: int(v[0]) for d, v in zip(degrees, y, strict=True)}
    for i in range(14, -1, -1):
        s[i] = (f[16 + i] - square(16 + i)) * pow(2, -1, P) % P
    return tuple((f[d] - square(d)) % P for d in (15, 14))


def q0_arc(base, vel, *higher, order=3):
    """Q0 Taylor curve with t running, truncated modulo t**order."""
    z = [nmod_poly(list(coeffs), P) for coeffs in zip(base, vel, *higher, strict=True)]
    t = nmod_poly([0, 1], P)
    M = z[:15] + [0, 1]
    x, y, z11 = M[14], M[13], M[11]
    Q, j, n6, n5, n4, n3, n2, n1, b, lam, eta = z[15:]
    d = t * x - 1
    f = y - b
    g = t * (z11 - b * x) + 2 * b - y
    N = [0, n1, n2, n3, n4, n5, n6, Q * g, j, t * Q * f, Q * d, 0, t * Q]
    mu = t * t * M[12] - d
    a6 = t**3 * (M[10] - b * f) - d * mu
    a5 = t * t * M[9] - g - f * mu
    a3 = t**3 * M[7] - g * mu - a5 - b * a6
    a = t * x - 2
    bb = y - 2 * b
    c = t * (z11 - 2 * b * x) - 2 * y + 6 * b
    u = t * t * n6 - Q * a6 - t * j * a
    w = t * n5 - Q * a5 - t * j * bb
    r = t * t * n3 - Q * a3 - t * j * c
    dd = r - (y - 3 * b) * u - (t * x - 3) * w
    flag = [
        2 * t * u * w,
        u * (2 * w * a + dd),
        t * w * (2 * u * bb + dd),
        2 * u * w * c + r * dd,
    ]
    assert flag[1][0] == (2 * Q * Q * b)[0] != 0
    inv = flag[1].inverse_series_trunc(order)
    corr = {k: eta * value * inv for k, value in zip((8, 6, 5, 3), flag, strict=True)}
    prod = original["prod"]
    return [
        (
            prod(M, M, k)
            - prod(N, N, k)
            + (lam * N[k] if k < len(N) else 0)
            + corr.get(k, 0)
        )
        % (t**order)
        for k in degrees
    ]


def q0_fold(base, img):
    def at(shift):
        point = base[:]
        point[0] = (point[0] + shift) % P
        cols = [
            [int(z[1]) for z in img(point, [int(i == j) for j in range(26)])]
            for i in range(26)
        ]
        jac = nmod_mat([c[1:] for c in cols], P)
        inv = jac.inv()
        tangent = q0_arc(point, [0] * 26)
        assert all(y[0] == t[0] for y, t in zip(img(point), tangent, strict=True))

        def correct(arc, k):
            return nmod_mat([[-int(y[k]) for y in arc[1:]]], P) * inv

        v = correct(tangent, 1)
        arc = q0_arc(point, [int(v[0, i]) for i in range(26)])
        assert all(y[1] == 0 for y in arc[1:])
        acc = correct(arc, 2)
        quadratic = (
            int(arc[0][2]) + sum(int(acc[0, i]) * cols[i][0] for i in range(26))
        ) % P
        return int(arc[0][1]), quadratic

    linear = at(0)[0]
    slope = (-2 * base[15] ** 2 * base[23]) % P
    assert (at(1)[0] - linear) % P == slope
    shift = (-linear * pow(slope, -1, P)) % P
    l0, c2 = at(shift)
    assert not l0 and c2
    print(
        "Q0 first derivative, s slope, M0 shift, exceptional second coefficient",
        linear,
        slope,
        shift,
        c2,
    )


def check(kind):
    base = [(i + 1) ** 2 + 7 for i in range(26)]

    def img(point, dr=None):
        dr = dr or [0] * 26
        return target(
            [nmod_poly([a, b], P) for a, b in zip(point, dr, strict=True)]
            + [nmod_poly([], P)],
            kind,
        )

    q0 = kind == "Q0"
    pivot = 19 if q0 else 20
    coefficient = 2 * base[15] * (1 if q0 else -1)
    old = residual(img(base))[1]
    base[pivot] = (base[pivot] - old * pow(coefficient, -1, P)) % P
    tau, r = residual(img(base))
    assert tau and not r
    rows = [
        [int(z[1]) for z in img(base, [int(i == j) for j in range(26)])]
        for i in range(26)
    ]
    J = nmod_mat(rows, P)
    A = nmod_mat([row[1:] for row in rows], P)
    assert A.det()
    v, dim = J.nullspace()
    assert dim == 1 and v[0, 0]
    m = [0] * 31
    for i, d in enumerate(degrees):
        m[d] = int(v[i, 0] / v[0, 0])
    assert m[3] == 1
    # Along the graph over Y5..Y30 move only Y6, equivalently R6.
    tangent = nmod_mat([[int(i == 6) for i in degrees[1:]]], P) * A.inv()
    vel = [int(tangent[0, i]) for i in range(26)]
    z = img(base, vel)
    assert all(
        int(w[1]) == int(d == 6) for d, w in zip(degrees[1:], z[1:], strict=True)
    )
    assert (int(z[0][1]) + m[6]) % P == 0
    curvature = sum(m[d] * int(w[2]) for d, w in zip(degrees, z, strict=True)) % P
    assert bool(curvature) == (kind in ("F", "U"))
    basis = [
        nmod_mat([[int(i == d) for i in degrees[1:]]], P) * A.inv() for d in (8, 6, 5)
    ]

    def quad(v):
        ys = img(base, [int(v[0, i]) for i in range(26)])
        return sum(m[d] * int(w[2]) for d, w in zip(degrees, ys, strict=True)) % P

    II = nmod_mat(
        [[(quad(i + j) - quad(i) - quad(j)) % P for j in basis] for i in basis], P
    )
    print("graph Hessian", int(II.det()))
    assert bool(II.det()) == (kind in ("F", "Q0"))
    if q0:
        assert (m[6] + base[13] - 4 * base[23]) % P == 0
        T = nmod_mat(
            [[m[i + j] for j in (0, 1, 2, 4)] for i in (0, 1, 2, 3, 4, 5, 6, 8)], P
        )
        assert T.rank() == 4
        print("Q0 mixed moment rank", T.rank())
        q0_fold(base, img)
    print(kind, base[pivot], tau, int(A.det()), (-m[6]) % P, curvature)


if __name__ == "__main__":
    print("Specializations on I=0. pivot tau det slope curvature_coefficient")
    for kind in ("Q0", "F", "U", "W"):
        check(kind)
