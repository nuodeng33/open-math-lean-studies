"""The normalized two-row scalar and the eight marked columns in note 90."""
from sg_exterior import (
    EPS, F, VIN, WIN, X, Y, ax, lin, lower, mul, q, scale, sumof,
)


def norm(a):
    return {k: F(v, 2**(k.bit_count()//2)) for k, v in a.items()}


def verify():
    w = norm(WIN)
    columns = [norm(v) for v in VIN]
    qx, qy, qsum = q(X), q(Y), q(lin(X, Y))
    for a in (0, 1):
        for i, (x, y, z) in enumerate(zip(qx, qy, qsum)):
            p = ax(x, -1, y) if a == 0 else ax(z, -1, sumof(x, y))

            def generator(f):
                return ax(mul(p, f), EPS[i], lower(p, f))

            assert not generator(w)
            for j, u in enumerate(columns):
                if j == i:
                    target = scale(2*EPS[i], columns[6+a])
                elif j == 6+a:
                    target = scale(2, columns[i])
                else:
                    target = {}
                assert generator(u) == target, (a, i, j)
    print("90 PASS. All 108 single-pair intertwining equations.")


if __name__ == "__main__":
    verify()
