"""Simultaneous comparison under arbitrary common residue-field extensions.

Run python check_lifts.py 4 for the full bound with NumPy. The very long
fourth degree may be omitted for a short test of degrees one to three.
"""
from sys import argv
from math import gcd
import numpy as np
from cases29 import ROWS
from check_extensions import character, traces, P, R, H


def power_trace(w, n):
    """Send z + z^-1 to z^n + z^-n for n dividing 12*24*29."""
    assert n > 0
    while n % 2 == 0:
        w = (w*w - 2) % R
        n //= 2
    while n % 3 == 0:
        w = (((w*w) % R - 3)*w) % R
        n //= 3
    if n == 29:
        x, y = 2, w
        for _ in range(28):
            x, y = y, (y*w - x) % R
        w = y
        n //= 29
    assert n == 1
    return w


def data(log, e):
    """Keep one index per Frobenius orbit and every boundary twist."""
    d = log.ndim
    size = sum(P**gcd(j, d) for j in range(d)) // d + 85

    def one(j):
        return traces(log, e, j) * traces(log, e, -j) % R

    values = one(1) + R*one(2)
    assert len(values) == log.size + 85
    keys, index = np.unique(values, return_index=True)
    assert len(keys) == size
    return keys, index


def projective(d, v, mult):
    return power_trace((v * pow(P, -d, R) - 2) % R, mult//d)


def lift(d, v, mult):
    return projective(d, v % R, mult) + R * projective(d, v // R, mult)


def direct(log, e, index, j):
    """One extra homomorphism, only for ties in the first two projections."""
    powers = np.array([pow(H, j*i, R) for i in range(29)], dtype=np.int64)

    def char(a):
        v = powers[(log*a) % 29]
        v[(0,) * log.ndim] = 0
        return v

    def pair(a, b):
        return char(a) * np.roll(char(b), 1, axis=0) % R

    if index < log.size - 2:
        shift = np.unravel_index(index+2, log.shape, order="F")
        term = pair(e[0], e[1])
        third = np.roll(char(e[2]), shift, axis=tuple(range(log.ndim)))
        return int(np.sum((term*third) % R, dtype=np.int64)) % R
    slot, m = divmod(index+2-log.size, 29)
    k = slot+1
    a, b = (e[i] for i in (1, 2, 3) if i != k)
    left = int(np.sum(pair(e[0], e[k]), dtype=np.int64)) % R
    right = int(np.sum(pair(a, b), dtype=np.int64)) % R
    return (left + right*int(powers[m])) % R


def third(table, e, mult, overlap):
    matches = set()
    if len(overlap):
        for d, (values, index) in enumerate(table, 1):
            raw = lift(d, values, mult)
            keep = np.flatnonzero(np.isin(raw, overlap))
            if not len(keep):
                continue
            log = character(d)
            for k in keep:
                v = int(index[k])
                norm = direct(log, e, v, 3)*direct(log, e, v, -3) % R
                w = projective(d, norm, mult)
                matches.add((int(raw[k]), int(w)))
            del log
    assert {x for x, _ in matches} == set(overlap)
    return matches


def compare(top):
    assert 1 <= top <= 4
    for i, (e, f, a, _, _) in enumerate(ROWS, 1):
        left = tuple(t*a % 29 for t in e)
        xs, ys = [], []
        for d in range(1, top+1):
            log = character(d)
            xs.append(data(log, left))
            ys.append(data(log, f))
            print(f"row={i} d={d} L={len(xs[-1][0])} R={len(ys[-1][0])}", flush=True)
            del log
        for mult in [12, 12*24*29]:
            def combine(table):
                return np.unique(np.concatenate(
                    [lift(d, x, mult) for d, (x, _) in enumerate(table, 1)]))
            x, y = combine(xs), combine(ys)
            overlap = np.intersect1d(x, y, assume_unique=True)
            L = third(xs, left, mult, overlap)
            Rhs = third(ys, f, mult, overlap)
            print(f"row={i} exponent={mult} L={len(x)} R={len(y)} "
                  f"two={len(overlap)} third_L={sorted(L)} third_R={sorted(Rhs)} "
                  f"common={len(L & Rhs)}", flush=True)
            assert not (L & Rhs)
            del x, y


if __name__ == "__main__":
    assert __debug__
    compare(int(argv[1]) if len(argv) > 1 else 3)
