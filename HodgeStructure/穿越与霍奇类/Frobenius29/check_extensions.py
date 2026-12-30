"""Independent exact separation via a finite-field transform, optional NumPy.

Use python check_extensions.py 1 2 3 4 to include the long fourth degree.
All arithmetic in the transform and signatures uses integers only.
"""
from math import isqrt
from sys import argv
import numpy as np
from cases29 import ROWS

P = 59
R = 199998791
assert all(R % d for d in range(2, isqrt(R) + 1))
assert (R - 1) % (29 * P) == 0
assert P * (R - 1) ** 2 < 2**63


def root(order):
    for i in range(2, R):
        x = pow(i, (R - 1) // order, R)
        if x != 1:
            assert pow(x, order, R) == 1
            return x


def fourier(order):
    return np.array([[pow(order, i * j, R) for i in range(P)] for j in range(P)],
                    dtype=np.int64)


F = fourier(root(P))
G = fourier(pow(root(P), -1, R))
assert np.array_equal(F @ G % R, P * np.eye(P, dtype=np.int64))
H = root(29)


def character(d):
    """Discrete label for a character of order 29 on nonzero elements."""
    a, *rest = np.ogrid[tuple(slice(P) for _ in range(d))] if d > 1 else [np.arange(P)]
    if d == 1:
        norm = a
    if d == 2:
        assert pow(P-1, (P-1)//2, P) == P-1
        b, = rest
        norm = a*a + b*b
    if d == 3:
        # Multiplication determinant in the basis 1, z, z^2 for z^3=z+8.
        assert all((i**3 - i - 8) % P for i in range(P))
        b, c = rest
        norm = (a*((a+c)**2 - b*(b+8*c)) - 8*c*(b*(a+c) - c*(b+8*c))
                + 8*b*(b*b - c*(a+c)))
    if d == 4:
        # i^2=-1 and v^2=1+i. The norm of 1+i is the nonsquare 2.
        assert all(pow(i, (P-1)//2, P) == P-1 for i in (2, P-1))
        b, c, e = rest
        norm = (a*a-b*b-c*c+e*e+2*c*e)**2 + (2*a*b-c*c+e*e-2*c*e)**2
    assert norm.dtype == np.int64 and np.count_nonzero(norm % P) == P**d - 1
    log = np.zeros(P, dtype=np.int64)
    assert len({pow(2, i, P) for i in range(P-1)}) == P-1
    for i in range(P-1):
        log[pow(2, i, P)] = i % 29
    return log[norm % P]


def transform(a, M):
    for axis in range(a.ndim):
        b = np.moveaxis(a, axis, -1)
        a = np.moveaxis((np.ascontiguousarray(b) @ M) % R, -1, axis)
    return a


def traces(log, e, label):
    powers = np.array([pow(H, (label*i) % 29, R) for i in range(29)], dtype=np.int64)
    zero = (0,) * log.ndim

    def char(a):
        v = powers[(a * log) % 29]
        v[zero] = 0
        return v

    def pair(a, b):
        return char(a) * np.roll(char(b), 1, axis=0) % R

    def jacobi(a, b):
        return int(np.sum(pair(a, b), dtype=np.int64)) % R

    x = transform(pair(e[0], e[1]), F)
    y = transform(char(e[2]), F)
    values = transform((x * y) % R, G)
    del x, y
    # Unit basis vector of F_{P^d} is (1,0,...,0). Fortran order drops 0,1.
    values = (values.ravel(order="F")[2:] * pow(log.size, -1, R)) % R
    edges = []
    for j in range(1, 4):
        first = jacobi(e[0], e[j])
        other = jacobi(*(e[i] for i in range(1, 4) if i != j))
        edges.extend((first + other*powers) % R)
    return np.concatenate((values, np.array(edges, dtype=np.int64)))


def keys(log, e):
    def one(j):
        return traces(log, e, j) * traces(log, e, -j) % R

    values = one(1) + R*one(2)
    assert len(values) == log.size - 2 + 3*29
    return np.unique(values)


def verify(d):
    assert 1 <= d <= 4
    log = character(d)
    for i, (e, f, a, _, _) in enumerate(ROWS, 1):
        x = keys(log, tuple(a*t % 29 for t in e))
        y = keys(log, f)
        common = np.intersect1d(x, y, assume_unique=True)
        print(f"d={d} row={i} candidates={log.size-2+3*29} "
              f"left={len(x)} right={len(y)} common={len(common)}", flush=True)
        assert not len(common)


if __name__ == "__main__":
    assert __debug__
    for degree in (map(int, argv[1:]) if len(argv) > 1 else [1, 2, 3]):
        verify(degree)
