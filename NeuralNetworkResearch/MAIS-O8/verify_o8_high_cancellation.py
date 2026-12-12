"""Finite geometry and descent tests for O8's remaining high charge."""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random


def grid(L, M, b):
    # Gaussian support does not force a particular trajectory through the state.
    nu = F(1, b)
    Z = 32*L*M
    seen = []
    words = []
    for p, c in product(range(L+1), range(1, L+1)):
        if p == c:
            continue
        label = 1 if c > p else -1
        phi = c-p+2*(c-L+1)
        first = Z*(c-L+2)-F(1, 2)
        second = (first-phi)/nu
        assert first and second
        x, y = max(first, 0), max(second, 0)
        margin = label*(M*x-nu*M*y)
        if c >= L-1:
            assert x and y and margin == M*label*phi >= M
        elif c < L-2:
            assert not x and not y
        else:
            assert not x
        if margin < 0:
            assert x == 0 and y > 0 and label == 1
            seen.append((p, c))
        if y and not x:
            assert c == L-2
        words.append((x, y, margin, label))
    assert seen == [(L-3, L-2)]
    A2 = (1+nu*nu)*M*M
    zmax = max(y for _, y, _, _ in words)
    wrong = max(x for x, _, _, s in words if s < 0)
    assert wrong > 8*M
    for x, y, margin, s in words:
        if x == wrong and s < 0:
            assert nu*M*y > M*x > A2/2
        if margin < 0:
            assert -margin == M/2 and y*2*M < zmax
    return len(words)


def exact_line(L):
    row = [(p, c) for p, c in product(range(L+1), range(1, L+1)) if p != c]
    count = 0
    for (a, b), (c, d), (e, f) in combinations(row, 3):
        det = (c-a)*(f-b)-(d-b)*(e-a)
        if not det:
            continue
        # Barycentric weights control every height by three small heights.
        for x, y in ((0, 1), (L, 1), (0, L), (L, L)):
            u = (x-a)*(f-b)-(y-b)*(e-a)
            v = (c-a)*(y-b)-(d-b)*(x-a)
            w = det-u-v
            assert (w*a+u*c+v*e, w*b+u*d+v*f) == (det*x, det*y)
            assert abs(u)+abs(v)+abs(w) <= 6*L*L*abs(det)
        count += 1
    return count


def descent():
    rng = Random(421300)
    tested = 0
    for _ in range(1200):
        # Units of M/16. Every single step is smaller than M.
        r = [rng.randrange(160, 321)]
        for k in range(60):
            r.append(max(20, r[-1]+rng.randrange(-15, 16)))
        while r[-1] >= 16:
            r.append(r[-1]-rng.randrange(1, 16))
        i = max(k for k, x in enumerate(r) if x >= 128)
        j = next(k for k in range(i+1, len(r)) if r[k] <= 64)
        assert all(64 < x < 144 for x in r[i:j])
        assert max(r[i:]) <= 144
        assert min(x*x for x in r[i:j]) > 8*16**2
        tested += 1
    return tested


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("grid inputs", sum(grid(*args) for args in product(
        range(4, 10), (2, 32, 1024), (8, 50, 2**20))))
    print("noncollinear triples", sum(exact_line(L) for L in range(4, 7)))
    print("last descents", descent())
