"""Exact algebra and a five-dimensional chain example. Run with SymPy."""

from fractions import Fraction
from itertools import permutations, product

from sympy import Matrix, cancel, expand, eye, rem, sign, symbols, zeros

if not __debug__:
    raise RuntimeError("Enable assertions")


def algebra():
    h, a, b, c = symbols("h a b c")
    d = Matrix([a, b, c])
    P = eye(3) - d * d.T / (1 + h)
    R = Matrix.vstack(Matrix([[h]]).row_join(d.T), (-d).row_join(P))
    S = (R.T * R - eye(4)).col_join((P * P - eye(3) + d * d.T).row_join(zeros(3, 1)))
    S = S.col_join((R * Matrix([h, a, b, c]) - Matrix([1, 0, 0, 0])).T)
    for expr in S:
        numerator = cancel(expr).as_numer_denom()[0]
        assert rem(numerator, c * c + h * h + a * a + b * b - 1, c) == 0
    a, b, x, y, z, q = symbols("a b x y z q")
    n10, n9, n7 = q * (x - a), q * (y - b), q * (z - a * (y - b) - b * (x - a))
    assert expand(q * (x - 2 * a) - (2 * n10 - q * x)) == 0
    assert expand(q * (y - 2 * b) - (2 * n9 - q * y)) == 0
    assert (
        expand(
            q * (z - 2 * a * y - 2 * b * x + 6 * a * b)
            - (3 * n7 + q * (2 * x * y - 2 * z) - n10 * y - n9 * x)
        )
        == 0
    )
    A, B = symbols("A B")
    for n in range(2, 6):
        w = list(symbols("w:5")[: n - 1])
        w.append(1 - sum(w))
        v = symbols("v:5")[:n]
        mean = sum(t * x for t, x in zip(w, v))
        var = sum(t * (x - mean) ** 2 for t, x in zip(w, v))
        pair = sum(w[i] * w[j] * (v[i] - v[j]) ** 2 for i in range(n) for j in range(i))
        assert expand(var - pair) == 0
        assert (
            expand(
                sum(t * (B - A * x) ** 2 for t, x in zip(w, v))
                - (B - A * mean) ** 2
                - A * A * var
            )
            == 0
        )
    assert Fraction(5, 2) / 10 == Fraction(1, 4)
    print("Rotation, velocity and variance identities passed")


def parity(perm):
    return (-1) ** sum(a > b for i, a in enumerate(perm) for b in perm[i + 1 :])


def faces():
    # Freudenthal triangulations with the outward-normal-first boundary sign.
    for omitted, side in product(range(5), (-1, 1)):
        for perm in permutations([j for j in range(5) if j != omitted]):
            v = [-1] * 5
            v[omitted] = side
            vertices = [tuple(v)]
            for j in perm:
                v[j] = 1
                vertices.append(tuple(v))
            yield side * (-1) ** omitted * parity(perm), vertices


def verify_example():
    p = (3, 5, 7, 11, 13)
    scale = 47
    # Compute the intersections with oriented rays in the first two slots.
    # At A=B=0 the perturbation has norm <= sqrt(3)*5 < 47-13.
    directions = [(1, 0), (-1, 0), (0, 1), (0, -1), (2, -7), (-9, 5)]
    for case in (0, 1):

        def at(v, case=case):
            a, b, x, y, z = [p[i] - scale * j for i, j in enumerate(v)]
            c = 5 * case
            return Matrix(
                [
                    a,
                    b,
                    x + 3 * a + 2 * b + c * v[1] * v[2],
                    y - 4 * b + c * v[0] * v[3],
                    z + a - b + c * v[0] * v[4],
                ]
            )

        boundary = {}
        degree = [0] * len(directions)
        count = 0
        for orientation, vertices in faces():
            M = Matrix.hstack(*(at(v) for v in vertices))
            # Pull the last-three-coordinate zero section back to this face.
            endpoints = []
            for i in range(5):
                js = [j for j in range(5) if i != j]
                R = Matrix([1] * 4).T.col_join(M[2:5, js])
                det = R.det()
                if det == 0:
                    assert R.row_join(Matrix([1, 0, 0, 0])).rank() > R.rank()
                    continue
                v = R.inv()[:, 0]
                if min(v) < 0:
                    continue
                assert min(v) > 0
                w = orientation * (-1) ** i * sign(det)
                key = tuple(M[:2, js] * v)
                boundary[key] = boundary.get(key, 0) + w
                endpoints.append(w)
            if endpoints:
                assert sorted(endpoints) == [-1, 1]
                count += 1
            else:
                continue
            det = M.det()
            assert det != 0
            inv = M.inv()
            for j, (a, b) in enumerate(directions):
                coeff = inv * Matrix([a, b, 0, 0, 0])
                if min(coeff) >= 0:
                    assert min(coeff) > 0
                    degree[j] += orientation * sign(det)
        assert count > 0 and all(x == 0 for x in boundary.values())
        assert degree == [-1] * len(degree)
        print("case", case, "segments", count, "boundary zero, ray degrees", degree)


if __name__ == "__main__":
    algebra()
    verify_example()
