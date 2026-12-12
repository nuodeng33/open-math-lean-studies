"""Finite rational checks for TWO-SYMMETRIC-RETURNS.md. Requires SymPy.

Use the normal coordinate (g/b)*Z. This makes the exact L=5
linearized recurrences rational on the chosen parameter grid.
Prescribed mask extensions are tested without enforcing sign guards.
"""
from itertools import product

from sympy import Matrix, Rational, eye, zeros


def geometry():
    ray, X = Matrix([48, -5, -16]), Matrix([1, 0, 3])
    off, ties = zeros(3, 1), []
    for coin in range(1, 6):
        for pos in range(6):
            if coin == pos:
                continue
            x = Matrix([1, pos, coin])
            if ray.dot(x) == 0:
                ties.append(x)
            if ray.dot(x) > 0:
                assert coin < 5
                off += x if pos > coin else -x
    assert ties == [X] and off == Matrix([2, 16, 1])
    w = off - X / 2
    assert w.dot(ray) == w.dot(X) == 0
    return X.dot(X) / (4 * w.dot(w))


def word(length):
    w = [1]
    while len(w) < length:
        w += [-s for s in w]
    assert len(w) == length
    return w


def check(h, t, N, offsets, periodic, ratio):
    # A0, A1, D0, D1, Z0, Z1 in physical row order within each type.
    q = 1 - h**2
    f = Matrix([2 * t, 1 - t**2]) / (1 + t**2)
    assert f.dot(f) == 1
    c = q * f[0] * f[1]
    d = Rational(1, 4096)
    p, r = N * d, d * h
    w = word(N)
    base = eye(6)
    base[:2, :2] -= d * q * f * f.T
    for j in range(2):
        base[j, 2 + j] = base[2 + j, j] = -r
    assert base[:4, :4] * f.col_join(h * f) == (1 - d) * f.col_join(h * f)
    powers = {}
    for signs in product((-1, 1), repeat=2):
        step = base.copy()
        for j, s in enumerate(signs):
            step[j, 4 + j] = -s * r
            step[4 + j, j] = -s * r * ratio
        powers[signs] = step

    active = [j for j in range(2) if j != periodic]
    kept = [0, 1, 2, 3] + ([] if periodic is None else [4 + periodic])
    labels = [i % 2 for i in kept]
    m, a = len(kept), len(active)
    scripts = [w[(i - offsets[j]) % N] for i in range(N) for j in range(2)]
    signs = list(zip(scripts[::2], scripts[1::2]))
    # Solve for the missing normals at a common start. Each propagates in
    # the previous block's orientation up to its offset, then is reset
    # to the independent signed-normal input of the new block.
    size = m + 2 * a
    unit = eye(size)
    Y = zeros(6, size)
    for i, j in enumerate(kept + [4 + j for j in active]):
        Y[j, :] = unit[i, :]
    pre = zeros(a, size)
    reads = []
    for i in range(N):
        for k, j in enumerate(active):
            if offsets[j] == i:
                pre[k, :] = Y[4 + j, :]
                Y[4 + j, :] = unit[m + a + k, :]
        reads.append(Y[:2, :])
        Y = powers[signs[i]] * Y
    # Transform inputs (Y0, unknown starting normals, new m) to (Y0,n,m).
    subst = unit.copy()
    subst[m:m + a, :] = pre
    inv = subst.inv()
    output = Y.extract(kept, range(size)) * inv
    reads = [mat * inv for mat in reads]
    P = output[:, :m]
    E = output[:, m:]
    coupling_labels = active * 2
    remainder = P - eye(m) - N * (base.extract(kept, kept) - eye(m))

    def test_bound(mat, rows, cols, bound):
        for i, j in product(range(mat.rows), range(mat.cols)):
            weight = 1 if rows[i] == cols[j] else c
            assert abs(mat[i, j]) <= bound * weight

    test_bound(remainder, labels, labels, 10 * p**2)
    test_bound(E, labels, coupling_labels, 4 * p)
    translations = {}
    for j in active:
        # Extend the next common block using two fresh sets of normal inputs.
        T = zeros(1, size + 2 * a)
        for i in range(N):
            idx = offsets[j] + i
            row = reads[idx % N][j, :]
            if idx < N:
                T[:, :size] += w[i] * row
            else:
                T[:, :size] += w[i] * row[:, :m] * output
                T[:, size:] += w[i] * row[:, m:]
        T *= r * ratio
        translations[j] = T
        test_bound(T, [j], labels + 2 * coupling_labels, 10 * d * p)

    # Independent direct multiplication. Alternate two different phase
    # schedules and recover the signed inputs supplied at each offset.
    for phase in (-1, 1):
        states = [Matrix([3, 2, 1, 4, -1, 2])]
        patterns = [(phase, -1, -phase), (1, -phase, phase)]
        for i in range(2 * N):
            sig = tuple(signs[i % N][j] * (1 if j == periodic else
                        patterns[j][1 + (i - offsets[j]) // N]) for j in range(2))
            states.append(powers[sig] * states[-1])
        inp = [states[0][j] for j in kept]
        for cycle in (0, 1):
            for which in (cycle, cycle + 1):
                inp.extend(patterns[j][which] * states[cycle * N + offsets[j]][4 + j]
                           for j in active)
        assert output * Matrix(inp[:size]) == states[N].extract(kept, [0])
        for j in active:
            jump = states[offsets[j]][4 + j] - states[N + offsets[j]][4 + j]
            assert (translations[j] * Matrix(inp))[0] == patterns[j][1] * jump


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    ratio = geometry()
    assert ratio == Rational(5, 517)
    count = periodic_count = 0
    for h, t in ((Rational(1, 1024), Rational(1, 3)),
                 (Rational(3, 5), Rational(1, 2**24)),
                 (1 - Rational(1, 2**24), Rational(1, 2)),
                 (Rational(3, 5), Rational(1, 2))):
        for N in (2, 4, 8):
            for offsets in [(0, i) for i in range(N)] + [(N - 1, N // 2)]:
                check(h, t, N, offsets, None, ratio)
                count += 1
            for j in (0, 1):
                check(h, t, N, (N - 1, 0), j, ratio)
                periodic_count += 1
    print("Two active rows", count, "periodic companion", periodic_count)
    print("Exact shifted transfers, weighted bounds and translation identities PASS")
