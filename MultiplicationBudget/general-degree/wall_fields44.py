"""Tangency of low-degree target fields to real seven-product walls."""

from collections import defaultdict
from itertools import combinations_with_replacement

import numpy as np
from flint import nmod_mat

p = 1009
rows = [3, *range(5, 43)]
weights = [44 - i for i in rows]
identity = np.eye(39, dtype=np.int64)
powers = np.empty((45, 45), dtype=np.int64)
powers[0] = 1
for k in range(1, 45):
    powers[k] = powers[k - 1] * np.arange(45) % p


def matrix(x):
    m, n = x.shape
    return nmod_mat(m, n, x.ravel().tolist(), p)


interp = np.array(matrix(powers).inv().tolist(), dtype=np.int64)


class Jet:
    def __init__(self, v, d=0):
        self.v = v % p
        self.d = d % p

    def __mul__(x, y):
        if isinstance(y, Jet):
            return Jet(x.v * y.v, x.v * y.d + x.d * y.v)
        return Jet(x.v * y, x.d * y)

    __rmul__ = __mul__

    def __add__(x, y):
        if isinstance(y, Jet):
            return Jet(x.v + y.v, x.d + y.d)
        return Jet(x.v + y, x.d)

    __radd__ = __add__

    def __neg__(x):
        return Jet(-x.v, -x.d)

    def __sub__(x, y):
        return x + (-y)

    def __rsub__(x, y):
        return (-x) + y

    def inv(x):
        k = pow(x.v, -1, p)
        return Jet(k, -(k * k % p) * x.d)


def polar(coords, mode):
    z = [Jet(int(v), e[:, None]) for v, e in zip(coords, identity, strict=True)]

    def lin(i, basis):
        return sum(z[k] * u for k, u in enumerate(basis, i))

    X, S, Q = map(Jet, powers[[1, 2, 4]])
    L = Q + lin(0, [S, X])
    H = Jet(powers[8]) + lin(2, powers[[6, 5, 4, 3, 2, 1]])
    T = H * L
    low = [H, Q, S, X]
    base = [T, *low, Jet(powers[0])]
    M = T + lin(8, low)
    R = H + lin(12, low[1:])
    N = lin(15, low)
    if mode in ("X", "S"):
        I = X if mode == "X" else S
        K = lin(19, [H, Q, S if mode == "X" else X])
        T2 = M + z[22] * R
        A = M * M - 2 * I * K - z[23] * K * K
        A2 = T2 * T2 - N * N
        G = (A2 - A) * (2 * z[22]).inv() + lin(31, base)
        F = A + z[24] * (A2 - A) + lin(25, base)
    else:
        K = lin(19, low)
        A = M * M - N * N + z[23] * (R * R - K * K)
        B = M * R - N * K
        F = A + z[24] * B + lin(25, base)
        G = B + lin(31, base)
    y = F * G + lin(37, base[:2])
    out = y.v @ interp % p
    J = y.d @ interp % p
    assert out[43] == 0 and out[44] == 1 and not J[:, 43:].any()
    return out[rows], J[:, rows]


hal = pow(2, -1, p)
qua = pow(4, -1, p)


def lin(xs, vs):
    return sum(x * v for x, v in zip(xs, vs, strict=True))


def add(xs, ys, a=1):
    return [x + a * y for x, y in zip(xs, ys, strict=True)]


def mul(xs, a):
    return [x * a for x in xs]


def evaluate(coords, mode):
    z = [Jet(int(v), e[:, None]) for v, e in zip(coords, identity, strict=True)]
    X, S, Q = map(Jet, powers[[1, 2, 4]])
    l, m, x6, x5, x4, x3, x2, x1 = z[:8]
    u = x6 - 2 * l
    v = x5 - 2 * m
    h = x3 - x6 * m - x5 * l + 2 * l * m
    P = z[8:12]
    R = [1, *z[12:15]]
    f, g, w = z[15:21], z[21:27], z[27:29]
    ell, rho, *tail = z[29:]
    j = u * v - 2 * h

    def prod(a, b):
        A, B, C, D = a
        E, F, G, I = b
        return [
            2 * A * E,
            2 * (A * G + C * E),
            2 * (A * I + D * E),
            2 * (B * G + C * F - u * B * F),
            2 * (B * I + D * F - v * B * F),
            2 * (C * I + D * G - h * B * F),
        ]

    def q(a):
        A, B, C, D = a
        return [
            A * A,
            2 * A * C,
            2 * A * D,
            2 * B * C - u * B * B,
            2 * B * D - v * B * B,
            2 * C * D - h * B * B,
        ]

    def diff(origin, inc):
        return add(prod(origin, inc), q(inc), rho)

    if mode in ("Q1", "Q2"):
        # x3 is the second position, the actual octic coefficient follows.
        A, C, D, E, *rest = tail
        k = 2 * E - u * D - v * C
        if not k.v or (x3 - ell).v == 0:
            raise ZeroDivisionError
        j = rho * k - rho * rho * C * D
        h = (u * v - j) * hal
        ell2 = x3
        x3 = h + x6 * m + x5 * l - 2 * l * m

        def q_inf(r, A, C, D, E):
            return [r * A * A, A * (u + C * r), A * (v + D * r), C, D, E]

        a = q_inf(rho, A, C, D, E)
        if mode == "Q1":
            b = q(rest)
        else:
            A2, C2, D2, t = rest
            if not t.v:
                raise ZeroDivisionError
            k2 = (k - rho * C * D + rho * t * t * C2 * D2) * t.inv()
            E2 = (u * D2 + v * C2 + k2) * hal
            b = q_inf(rho * t, A2, C2, D2, E2)
        W = add(mul(add(b, a, -1), (ell2 - ell).inv()), q(R), -ell - ell2)
        U = add(add(a, W, -ell), q(R), -ell * ell)
    elif mode in ("I", "J"):
        z1 = tail[:4]
        if mode == "I":
            V = diff(R, tail[4:])
        else:
            # g,j previously at indices 13,14 now encode two scaled residues
            a, b, c, d = tail[4:]
            h0 = R[1]
            if not h0.v:
                raise ZeroDivisionError
            R0 = [1, h0, 0, 0]
            other = [1, -h0, 0, 0]
            delta = [0, 0, z[13], z[14]]
            R = add(R0, delta, rho)
            V = add(diff(other, [a, b, c, d]), diff(R0, delta), -1)
        Z = add(q(z1), q(R), -ell * ell)
        W = mul(add(V, Z, -rho), (1 - rho * ell).inv())
        U = add(Z, W, -ell)
    elif mode == "B0":
        # rho plays the role of signed t, x3 is the position step multiplier.
        s, t, c, alpha, beta1, n1, n2, n3 = tail
        r = x3
        if not (r * s * t * c * u * v * (s * s - t * t)).v:
            raise ZeroDivisionError
        d = v * c * u.inv() + rho * beta1
        j = c * d * (s * t * s * t).inv()
        h = (u * v - j) * hal
        x3 = h + x6 * m + x5 * l - 2 * l * m

        def b0(b):
            return [0, b, (u * b + c * b.inv()) * hal, (v * b + d * b.inv()) * hal]

        base1, base2 = b0(s), b0(t)
        b = base2[2] * base1[2].inv()
        delta = rho * rho * r
        t1 = add(base1, [rho * (b + rho * alpha), 0, 0, 0])
        z2 = add(base2, [rho, 0, 0, 0])
        d0 = [
            (b + rho * alpha) * (b + rho * alpha) - 1,
            2 * base1[2] * alpha,
            2 * base1[3] * alpha + beta1 * (b * s.inv() - t.inv()),
            0,
            0,
            0,
        ]
        v1 = [0, n1, n2, n3]
        dvd = add(mul(d0, r.inv()), add(prod(t1, v1), q(v1), delta))
        W = add(dvd, q(R), -2 * ell - delta)
        U = add(add(q(z2), W, -ell), q(R), -ell * ell)
    elif mode in ("A", "B"):
        if mode == "A":
            a, b, c, d, e, i, k, n = tail
            if not (a * b).v:
                raise ZeroDivisionError
            base1, base2 = [a, b, 0, 0], [a, -b, 0, 0]
            dr1, dr2 = [c, d, e, i], [0, 0, k, n]
        else:
            s, t, c, a, b, k, i, n = tail
            if not (s * t * c * j * (s * s - t * t)).v:
                raise ZeroDivisionError
            d = j * s * s * t * t * c.inv()
            if not (u * d - v * c).v:
                raise ZeroDivisionError

            def base(b):
                return [0, b, (u * b + c * b.inv()) * hal, (v * b + d * b.inv()) * hal]

            base1, base2 = base(s), base(t)
            dr1, dr2 = [a, k, i, n], [b, 0, 0, 0]
        a = q(add(base2, dr2, rho))
        W = add(add(diff(base1, dr1), diff(base2, dr2), -1), q(R), -2 * ell - rho)
        U = add(add(a, W, -ell), q(R), -ell * ell)
    else:
        raise ValueError(mode)
    if not h.v:
        raise ZeroDivisionError
    M = mul(add(q(P), U, -1), qua)
    N = mul(add(prod(P, R), W, -1), qua)
    L = Q + l * S + m * X
    H = Jet(powers[8]) + lin([x6, x5, x4, x3, x2, x1], powers[[6, 5, 4, 3, 2, 1]])
    T = H * L
    low = [H, L, S, X]
    basis = [T, *low, Jet(powers[0])]
    bar = [H * H, H * S, H * X, L * S, L * X, S * X]
    F = T * T + T * lin(P, low) + lin(M, bar) + lin(f, basis)
    G = T * lin(R, low) + lin(N, bar) + lin(g, basis)
    y = F * G + lin(w, basis[:2])
    out = y.v @ interp % p
    J = y.d @ interp % p
    assert out[43] == 0 and out[44] == 1 and not J[:, 43:].any()
    return out[rows], J[:, rows]


def samples(mode):
    state = 3107
    while True:
        raw = []
        for i in range(39):
            state = state * 48271 % 2147483647
            raw.append(state % p)
        raw[30] = 0
        try:
            y, J = evaluate(raw, mode)
        except ZeroDivisionError:
            continue
        yield raw, y, J


delta = np.zeros((39, 39), dtype=np.int64)
for j, i in enumerate([6, 5, 4, 3, 2, 1], 2):
    if i in rows:
        delta[j, rows.index(i)] = 1
roots = {s * s % p: s for s in range(p)}


def candidates(mode, witness=False):
    seed = 3107
    if mode in ("Q1", "Q2"):
        for raw, y, J in samples(mode):
            JJ = matrix(J)
            if not JJ.det():
                continue
            n = np.array(JJ.inv().tolist(), dtype=np.int64)[:, 30]
            yield (raw, y, J, n) if witness else (y, n)
    while True:
        z = []
        for i in range(39):
            seed = seed * 48271 % 2147483647
            z.append(seed % p)
        if mode != "fold":
            z[23] = 0
        if mode in ("X", "S") and not z[22]:
            continue
        if mode == "fold" and not z[23]:
            continue
        if (z[5] - z[0] * z[3] - z[1] * z[2] + 2 * z[0] * z[1]) % p == 0:
            continue
        y, J = polar(z, mode)
        if mode != "fold":
            JJ = matrix(J)
            if JJ.det() == 0:
                continue
            n = np.array(JJ.inv().tolist(), dtype=np.int64)[:, 23]
            yield (z, y, J, n) if witness else (y, n)
            continue
        c = int(matrix(J).det())
        right = int(matrix((J + delta) % p).det())
        left = int(matrix((J - delta) % p).det())
        b = (right - left) * 505 % p
        a = (right - c - b) % p
        if not a:
            continue
        disc = (b * b - 4 * a * c) % p
        if disc not in roots or disc == 0:
            continue
        for s in (-roots[disc], roots[disc]):
            t = ((s - b) * pow(2 * a, -1, p)) % p
            jj = (J + t * delta) % p
            K, k = matrix(jj).nullspace()
            assert k == 1
            n = np.array(K.tolist(), dtype=np.int64)[:, 0]
            assert not np.any((jj @ n) % p) and n.any()
            a0 = (y + t * J[38]) % p
            z0 = z.copy()
            z0[38] = (z0[38] + t) % p
            yield (z0, a0, jj, n) if witness else (a0, n)


def blocks(max_order):
    out = defaultdict(list)
    for d in range(max_order + 1):
        for vs in combinations_with_replacement(range(39), d):
            s = sum(weights[j] for j in vs)
            for i in range(39):
                out[s - weights[i]].append((i, vs))
    return out


def run(mode, max_order=2):
    tmp = blocks(max_order)
    needed = max(map(len, tmp.values())) + 8
    it = candidates(mode)
    sample = [next(it) for _ in range(needed)]
    y = np.stack([a for a, b in sample])
    n = np.stack([b for a, b in sample])
    assert not np.any(np.sum(n * y * weights, axis=1) % p)
    total = defect = 0
    for d, vs in sorted(tmp.items()):
        a = np.empty((needed, len(vs)), dtype=np.int64)
        for j, (i, I) in enumerate(vs):
            a[:, j] = n[:, i]
            for k in I:
                a[:, j] = a[:, j] * y[:, k] % p
        rank = matrix(a).rank()
        gap = len(vs) - rank
        assert gap == int(d in [0, *weights]), (mode, d, rank, len(vs))
        total += len(vs)
        defect += gap
    assert (needed, len(tmp), total, defect) == (605, 121, 31980, 40)
    print(
        mode,
        needed,
        "samples,",
        len(tmp),
        "weights, total rank",
        total - defect,
        flush=True,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for kind in ("I", "J", "A", "B", "B0", "Q1", "Q2"):
        _, y, J = next(samples(kind))
        d = int(matrix(J).det())
        assert d and matrix(np.delete(J, 30, axis=0)).rank() == 38
        print(kind, "chart determinant", d)
    for kind in ("fold", "D", "S", "X", "Q1", "Q2"):
        run(kind)
