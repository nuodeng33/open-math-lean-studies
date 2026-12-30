"""The only local linear algebra needed by the arbitrary-slot transfer.

Rows are transposed equations of the indicated operators. Gaussian
elimination is exact. No rank is inferred from floating-point evidence.
"""
from fractions import Fraction as F
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "SpinGain"))
from sg_exterior import (
    EPS, VIN, WIN, X, Y, ax, lin, lower, mul, q, scale, sumof,
)


def norm(a):
    return {k: F(v, 2**(k.bit_count()//2)) for k, v in a.items()}


def pair_forms(i):
    dx, dy, ds = q(X), q(Y), q(lin(X, Y))
    return ax(dx[i], -1, dy[i]), ax(ds[i], -1, sumof(dx[i], dy[i]))


def equation(a, basis):
    while a:
        key = min(a)
        if key in basis:
            a = ax(a, -a[key], basis[key])
        else:
            basis[key] = scale(F(1, a[key]), a)
            return


def test(vector):
    basis = {}
    datum = norm(VIN[0] if vector else WIN)
    even = [m for m in range(256) if m.bit_count() % 2 == 0]
    for i in range(6):
        for p in pair_forms(i):
            def adjoint(m):
                return ax(lower(p, m), EPS[i], mul(p, m))

            for mask in even:
                e = {mask: 1}
                row = adjoint(e)
                if vector and i == 0:
                    row = ax(adjoint(row), -4, e)
                assert not sum(v*datum.get(k, 0) for k, v in row.items())
                equation(row, basis)
    assert len(basis) == 127
    print("vector" if vector else "scalar", "rank", len(basis), "nullity", len(even)-len(basis))


if __name__ == "__main__":
    test(False)
    test(True)
