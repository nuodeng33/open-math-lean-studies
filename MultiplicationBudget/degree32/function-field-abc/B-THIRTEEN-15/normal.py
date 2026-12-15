"""Jacobian identity comparing the 19D template with all ordered B parameters."""

import sys
from pathlib import Path

from flint import fmpq as Q
from flint import fmpq_mat as Mat
from flint import fmpq_poly as Poly

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "B-SEVEN-15"))
from gate import X, jac

if not __debug__:
    raise RuntimeError("Enable assertions")


def check_at(C, U, W, n, rho):
    J, t = divmod(U, C)
    K, w = divmod(W, C)
    theta = t[3]
    e = w[3] / theta
    D = C + e
    B = (e * J - K) / 2
    M = U - B
    V = W - e * U + 2 * D * B
    assert V.degree() <= 2 and n and theta
    src = [
        D[3],
        0,
        D[2],
        0,
        D[1],
        0,
        D[0],
        M[5],
        0,
        M[4],
        M[3],
        0,
        M[2],
        0,
        M[1],
        0,
        M[0],
        0,
        B[2],
        B[1],
        n,
        B[0],
        V[2],
        V[1],
        n * e,
        V[0],
        rho,
    ]
    s = M[5] - 2 * D[3]
    ell = D[3] - M[5]
    a = [Q(0)]
    rem = divmod(M, D)[1]
    for i in range(1, 6):
        rem = rem * X
        a.append(rem[4] / 2)
        rem -= D * rem[4]
    assert 2 * a[1] == theta
    delta = (a[3] - s * a[2]) * (a[3] - ell * a[2]) - a[1] * (
        a[5] - (s + ell) * a[4] + s * ell * a[3]
    )

    def vec(l, o):
        return [l[j] for j in range(3, 16)] + [o[j] for j in range(1, 7)]

    Y = X * 0
    columns = [vec(X**j * (U**2 + rho - X * n * n), Y) for j in range(4)]
    columns.extend(vec(X**j * (2 * C * U + W), Y) for j in range(6))
    columns.extend(vec(X**j * U, X**j * n) for j in range(7))
    columns.extend([vec(-2 * n * C * X, W), vec(C, Y)])
    det = Mat(columns).det()
    F = jac(src)
    high = [
        i for i, power in enumerate([3, *range(5, 31)]) if power % 2 and power >= 15
    ]
    normal = [1, 3, 5, 8, 11, 13, 15, 17]
    assert all(not F[i, j] for i in high for j in range(27) if j not in normal)
    block = Mat([[F[i, j] for j in normal] for i in high]).det()
    assert abs(block) == abs(384 * n * delta)
    assert abs(F.det()) == abs(3072 * theta * delta * det)
    return delta, det, F.det()


def main():
    for s in (-1, 0, 1):
        got = check_at(
            Poly([2, 1, 1, 1, 1]),
            Poly([3, 1, -2, 2, 1, -1, 1]),
            Poly([2, 3, 1, 1, 1, 1, s]),
            Q(1),
            Q(1),
        )
        print("Delta, det 19, det 27", *got)
        assert got[0] == [Q(-25), Q(-327, 16), Q(-131, 8)][s + 1]
    for i in range(1, 6):
        check_at(
            Poly([2, i, -1, 1, 1]),
            Poly([-1, 1, 0, i, -1, 2, 1]),
            Poly([i, -1, 2 * i, -2, 1, 0, 3]),
            Q(i + 1, 3),
            Q(-i, 7),
        )
    print("normal block and determinant comparison OK")


if __name__ == "__main__":
    main()
