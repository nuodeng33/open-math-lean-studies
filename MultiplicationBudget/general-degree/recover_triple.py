"""Recover the second triple at the twelve-product boundary using only spaces."""

from itertools import combinations_with_replacement
from random import Random

import sympy as s

x = s.symbols("x")


def coeff(v):
    return s.Matrix.hstack(
        *[
            s.Matrix(s.Poly(f, x).all_coeffs()[::-1] + [0] * (65 - s.degree(f, x) - 1))
            for f in v
        ]
    )


def data():
    rng = Random(12)
    U = [x]
    labels = [1]

    def line(h):
        return U[labels.index(h)] + sum(
            rng.randrange(-15, 16) * z for z, j in zip(U, labels) if j < h
        )

    for a, b in ((1, 1), (2, 2), (4, 4), (8, 4), (12, 4), (16, 16), (16, 16), (16, 16)):
        z = s.expand(line(a) * line(b))
        h = a + b
        if h in labels:
            z -= U[labels.index(h)]
            h = 28
        U.append(s.expand(z))
        labels.append(h)
    pairs = [(line(32), line(32)) for _ in range(3)]
    return U, pairs


def contraction_pencil(U, Z):
    n = len(U)
    ij = list(combinations_with_replacement(range(n), 2))
    A = coeff([u * v for u, v in combinations_with_replacement(U, 2)] + U + Z)
    M, piv = A.rref()
    assert max(piv) < len(ij) + n

    def tensor(j):
        w = s.zeros(M.cols, 1)
        w[j] = 1
        for k, t in enumerate(piv):
            w[t] = -M[k, j]
        Q = s.zeros(n, n)
        for a, (i, k) in enumerate(ij):
            Q[i, k] += w[a]
            Q[k, i] += w[a]
        return Q[:, -3:]

    B = s.Matrix.hstack(*[tensor(j) for j in range(len(ij) + n) if j not in piv])
    K = s.Matrix.hstack(*B.columnspace())
    assert K.rows == 9 and K.cols == 3 and K[-3:, :] == s.zeros(3)
    # Change of sign since the target column was put on the left.
    lifts = [-tensor(j) for j in range(A.cols - 3, A.cols)]
    C = [s.Matrix.hstack(*(L[:, i] for L in lifts)) for i in range(3)]
    q = s.Matrix.hstack(*K.row_join(C[0]).T.nullspace()).T
    D1, D2 = q * C[1], q * C[2]
    assert D1.shape == (3, 3) and D1.det()
    E = D1.inv() * D2
    return E, lifts


def spectral_count(U, Z):
    """Count split directions given a general complex-generated real block."""
    from parallel_counts import signs

    E, lifts = contraction_pencil(U, Z)
    t = s.symbols("t")
    P = s.Poly(E.charpoly(t).as_expr(), t, domain=s.QQ)
    if not P.is_sqf:
        raise ValueError("repeat spectral root")
    J = (t * s.eye(3) - E).adjugate()
    for j in range(3):
        Q = sum((c * L[-3:, :] for c, L in zip(J[:, j], lifts)), s.zeros(3))
        if s.Poly(Q.det(), t, domain=s.QQ).rem(P):
            raise ValueError("top rank above two")
        for a, b in [(0, 1), (0, 2), (1, 2)]:
            d = s.Poly(-Q.extract([a, b], [a, b]).det(), t, domain=s.QQ)
            if d.gcd(P).degree() == 0:
                return signs(P, d)[1]
    raise ValueError("change eigenvector column or testing plane")


def recover(U, Z):
    E, lifts = contraction_pencil(U, Z)
    print("eigenvalues", s.factor(E.charpoly().as_expr()))
    real = []
    for lam, m, vecs in E.eigenvects():
        assert m == 1
        if lam.is_real:
            v = vecs[0]
            A = sum((t * M[-3:, :] for t, M in zip(v, lifts)), s.zeros(3))
            assert A.rank() == 2
            j = A.rref()[1]
            det = A.extract(j, j).det()
            real.append((v, det < 0))
    return real


def main():
    U, pairs = data()
    D = s.Matrix([[1, 2, 3], [2, -1, 1], [1, 4, 2]])
    for index in range(3):
        P = [s.expand(a * b) for a, b in pairs]
        if index == 1:
            a, b = pairs[0]
            P[0] = s.expand((a * a + b * b) / 2)
        if index == 2:
            a, b = pairs[0]
            c, d = pairs[1]
            P[0], P[1] = s.expand(a * c - b * d), s.expand(a * d + b * c)
        Z = list(D * s.Matrix(P) + s.Matrix(U[:3]))
        found = recover(U, Z)
        rows = []
        for v, split in found:
            w = D.T * v
            js = [j for j in range(3) if w[j]]
            assert len(js) == 1
            rows.append((js[0], bool(split)))
        rows.sort()
        print("real directions and split tests", rows)
        assert (
            rows
            == [
                [(0, True), (1, True), (2, True)],
                [(0, False), (1, True), (2, True)],
                [(2, True)],
            ][index]
        )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
