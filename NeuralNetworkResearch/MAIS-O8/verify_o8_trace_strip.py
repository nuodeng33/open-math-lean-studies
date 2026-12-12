"""Exact finite checks for TRACE-STRIP.md. Requires SymPy and assertions."""
from sympy import Matrix, Rational, cancel, eye, symbols, zeros


def zero(mat):
    return all(cancel(entry) == 0 for entry in mat)


def data_check():
    # Reconstruct L=5, diversity 1/5. Integer weights are 125 times the data weights.
    data = [(Matrix([1, p, c]), 1 if c > p else -1, 21 if c == 5 else 1)
            for c in range(1, 6) for p in range(6) if p != c]
    assert sum(weight for _, _, weight in data) == 125
    u, v, X = Matrix([48, -5, -16]), Matrix([15, 20, -14]), Matrix([1, 0, 3])
    assert [x for x, _, _ in data if not u.dot(x)] == [X]
    assert all(v.dot(x) for x, _, _ in data)
    gram = zeros(2)
    for x, _, weight in data:
        z = Matrix([max(0, ray.dot(x)) for ray in (u, v)])
        gram += weight * z * z.T
    assert gram == Matrix([[2368, 3774], [3774, 62280]])

    def grad(ray, bit):
        return sum((weight * y * x for x, y, weight in data
                    if ray.dot(x) > 0 or (bit and ray.dot(x) == 0)), zeros(3, 1)) / 250

    off, on, h = grad(u, False), grad(u, True), grad(v, False)
    assert u.dot(off) == u.dot(on) == v.dot(h) == 0
    k, e = (on + off) / 2, (on - off) / 2
    assert k == Matrix([-3, -32, 1]) / 500 and e == X / 500
    assert h == Matrix([36, 113, 200]) / 250 and k.dot(e) == 0
    rho2 = gram[0, 1]**2 / (gram[0, 0] * gram[1, 1])
    assert rho2 == Rational(10693, 110720)
    return X, k, e, h, rho2


def verify():
    X, k, e, h, rho2 = data_check()
    s = Rational(1, 16)
    p, c2 = 1 - s, s * (2 - s) * rho2
    P0 = Matrix([[p, -1], [-c2, -p]])
    R = p**2 + c2
    assert P0**2 == R * eye(2)
    assert R == Rational(25243483, 28344320)
    assert 0 < R < Rational(19, 20)**2 and 2 * R**4 > 1

    a, b, r, alpha, t = symbols("a b r alpha t")
    P = eye(2) + alpha * (P0 - eye(2))
    A, B = Matrix([-1, a]), Matrix([-1, b])
    W = (2 * k).col_join(-(a + b) * h) / (1 - r)
    he = Matrix([2 * k.dot(k), -(a + b) * h.dot(h)]) / (1 - r)
    ho = Matrix([(1 + r) * k.dot(k) / (1 - r) + e.dot(e),
                 -(r * a + b) * h.dot(h) / (1 - r)])
    eq_even, eq_odd = B - P * A - t * he, r * A - P * B - t * ho
    eq = eq_even.col_join(eq_odd)
    start = {a: s, b: (P0 * A.subs(a, s))[1], r: R, alpha: 1, t: 0}
    assert zero(eq.subs(start))

    def K(m):
        return (k + m * e).col_join(zeros(3, 1)).row_join(zeros(3, 1).col_join(h))

    # Work in (readout, hidden displacement / step), so each exact
    # derivative has upper-right block t K^T and lower-left block K.
    def step(m):
        return P.row_join(t * K(m).T).col_join(K(m).row_join(eye(6)))

    state = A.col_join(W)
    for m in (-1, 1):
        middle = step(m) * state
        Wo = middle[2:, :]
        assert cancel(X.dot(W[:3, :])) == 0
        assert m * cancel(X.dot(Wo[:3, :])) < 0
        assert zero(K(m).T * W - he) and zero(K(-m).T * Wo - ho)
        assert zero(Wo + K(-m) * B - r * W)
        pair = step(-m) * middle
        # The residual factors through exactly the four equations of the note.
        err = (P * eq_even + eq_odd).col_join(K(-m) * eq_even)
        assert zero(r * state - pair - err)
        assert zero((pair - R * state).subs(start))

    jac = eq.jacobian((a, b, r, alpha)).subs(start)
    assert jac.det() == 2 * (1 - R) > 0
    derivative = -jac.inv() * eq.diff(t).subs(start)
    omega = -2 * derivative[3]
    assert omega == Rational(5498886656, 9690115625) and 0 < omega < 1
    print("Exact data, two weak pairs and full derivative identities PASS")
    print("R =", R, "Jacobian determinant =", jac.det(), "trace coefficient =", omega)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    verify()
