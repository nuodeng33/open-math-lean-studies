"""Two regular real families at H=0. Run beside square_zero32.py."""

import sympy as s

import square_zero32 as m


def check(Q, sign):
    r = sign * s.sqrt(2) / 2
    fixed = {m.j: -r / 5, m.g: -s.Rational(3, 5), m.t: 1, m.W: r * m.f}
    data = {
        m.alpha: -s.Rational(28, 25) * m.t**2,
        m.eta: 21 * r * m.t**3 / 125,
        m.rho: s.Rational(819, 5000) * m.t**4,
        m.b0: m.b * m.t,
        m.c0: m.c * m.t**2,
        m.h: m.w * m.t**3,
        m.x0: m.x * m.t**4,
        m.y0: m.y * m.t**5,
        m.z0: m.z * m.t**6,
        **dict.fromkeys(m.layer2, 0),
    }
    P = [row.xreplace(data).expand() for row in Q]
    V = [row.xreplace(fixed).expand() for row in P]
    assert all(V[i] == 0 for i in [0, 2, 7, 8, 9])
    cols = [m.f**3, m.f * m.V, m.f * m.d, 1]

    def row(p):
        c = s.Poly(p, m.f, m.V, m.d)
        v = [c.coeff_monomial(z) for z in cols]
        assert s.expand(sum(x * y for x, y in zip(v, cols, strict=True)) - p) == 0
        return v

    M = s.Matrix([row(V[i]) for i in [4, 5, 10]])
    assert M[:, :3].det() == -602 * r / 625
    assert M[:, 3].jacobian([m.x, m.y, m.z]) == s.eye(3)
    example = fixed | {
        m.f: r,
        m.d: 0,
        m.V: 1,
        m.W: s.S.Half,
        m.b: 0,
        m.c: 0,
        m.w: 0,
        m.x: -s.Rational(159, 200),
        m.y: 317 * r / 250,
        m.z: s.Rational(2113, 2500),
    }
    assert not any(u.xreplace(example).expand() for u in P[:11])
    N = P[11].xreplace(example).expand()
    assert N == -47 * r / 10
    assert s.expand(s.S(3) / 2 + N * (N + 4 * r)) == s.Rational(629, 200)
    assert s.expand(s.S(3) / 2 + 8 * N * r + 3 * N**2) == s.Rational(3167, 200)
    X = (
        s.Matrix(P[:7])
        .jacobian([m.f, m.W, m.d, m.V, m.j, m.g, m.t])
        .xreplace(example)
        .applyfunc(s.expand)
    )
    det = X.det(method="domain-ge")
    assert det == 38324223 * r / 31250000
    print(
        "r",
        r,
        "three-row determinant",
        M[:, :3].det(),
        "full determinant",
        det,
        "guards 629/200 and 3167/200",
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    rows = m.rows()
    for sign in [1, -1]:
        check(rows, sign)
    print("PASS")
