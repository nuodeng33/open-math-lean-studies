"""Exact integer autocorrelations, no extension or numerical library required."""
from math import isqrt
from cases29 import ROWS


def period_tests():
    for i, (e, f, scalar, labels, split) in enumerate(ROWS, 1):
        a = tuple(scalar*x % 29 for x in e)
        for b in (a, f):
            assert all(0 < x < 29 for x in b) and sum(b) % 29 == 0
            assert all((x+y) % 29 for x in b for y in b)
            assert all(sum(j*x % 29 for x in b) == 58 for j in labels)

        def vector(b, k):
            return tuple(abs(29 - j*b[0] % 29 - j*b[k] % 29) for j in labels)

        x = vector(a, split)
        y = [(1, 1)] + [vector(f, j) for j in range(1, 4)]
        determinants = [x[0]*w - x[1]*v for v, w in y]
        assert all(determinants)
        print(f"row={i} labels={labels} vector={x} comparisons={y} det={determinants}")


def logs(p):
    assert p % 29 == 1 and all(p % i for i in range(2, isqrt(p) + 1))
    for g in range(2, p):
        table = {pow(g, i, p): i % 29 for i in range(p - 1)}
        if len(table) == p - 1:
            return table
    raise ArithmeticError


def exact_norm(counts):
    corr = [sum(counts[i] * counts[(i+j) % 29] for i in range(29))
            for j in range(29)]
    return tuple(x - corr[-1] for x in corr[:-1])


def values(p, b, log):
    def counts(terms):
        z = [0]*29
        for t in terms:
            z[t % 29] += 1
        return z

    def jacobi(i, j):
        return counts(i*log[x] + j*log[(1-x) % p] for x in range(2, p))

    norms = set()
    for t in range(2, p):
        v = counts(b[0]*log[x]+b[1]*log[x-1]+b[2]*log[(x-t) % p]
                   for x in range(2, p) if x != t)
        norms.add(exact_norm(v))
    for j in (1, 2, 3):
        first = jacobi(b[0], b[j])
        other = jacobi(*(b[i] for i in (1, 2, 3) if i != j))
        for m in range(29):
            norms.add(exact_norm([first[k] + other[(k-m) % 29] for k in range(29)]))
    assert len(norms) == p + 85
    return norms


if __name__ == "__main__":
    assert __debug__
    period_tests()
    for p in (59, 233, 349):
        log = logs(p)
        for i, (e, f, a, _, _) in enumerate(ROWS, 1):
            x = values(p, tuple(a*t % 29 for t in e), log)
            y = values(p, f, log)
            print(f"q={p} row={i} left={len(x)} right={len(y)} common={len(x & y)}")
            assert x.isdisjoint(y)
