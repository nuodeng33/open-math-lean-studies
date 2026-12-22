"""Certified check of divisorial contraction for the weak degree-44 chart."""

from flint import nmod_mat, nmod_poly

p = 65537
prefix_weights = [2, 3, 2, 3, 5]
kernel_weights = (
    [4, 6, 7]
    + [4, 8]
    + list(range(16, 9, -1))
    + list(range(24, 17, -1))
    + [4]
    + list(range(12, 5, -1))
    + list(range(20, 13, -1))
    + [32, 36, 40, 42, 43, 44]
)
rows = [40] + list(range(38, -1, -1))
target_weights = [44 - i for i in rows]
weight = sum(target_weights) - sum(kernel_weights)
assert len(kernel_weights) == len(rows) == 40 and weight == 289


def X(i):
    return [0] * i + [1]


def comb(*terms):
    out = [0] * max(len(x) for c, x in terms)
    for c, x in terms:
        for j, y in enumerate(x):
            out[j] += c * y
    return [a % p for a in out]


def plus(*vs):
    return comb(*[(1, x) for x in vs])


def times(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return [a % p for a in out]


def jac(z):
    d, e, u, v, w = z[:5]
    x = z[5:]
    H = [0, x[2], x[1], w, x[0], v, u, 0, 1]
    L = [0, e, d, 0, 1]
    T = times(H, L)
    H2 = times(H, H)
    M = comb((1, times(L, L)), (x[3], L), (x[4], [1]))
    N = plus(L, [x[19]])
    C = x[5:12]
    E = x[20:27]
    F = plus(times(H2, M), times(H, C), x[12:19])
    G = plus(times(H2, N), times(H, E), x[27:34])
    K = comb(
        (1, times(comb((2, times(H, M)), (1, C)), G)),
        (1, times(comb((2, times(H, N)), (1, E)), F)),
        (x[34], L),
        (x[35], [1]),
    )

    def shifts(a, indices):
        return [[0] * i + a for i in indices]

    def block(D):
        return [times(H2, D)] + shifts(times(H, D), range(7)) + shifts(D, range(7))

    cols = (
        shifts(K, (4, 2, 1))
        + [times(times(H, T), G)]
        + block(G)
        + block(F)
        + [T, H, X(4), X(2), X(1), X(0)]
    )
    assert len(cols) == 40 and all(
        len(c) <= 41 and (len(c) < 40 or c[39] == 0) for c in cols
    )
    return nmod_mat(40, 40, [c[i] if i < len(c) else 0 for c in cols for i in rows], p)


def vectors(seed):
    vals = []
    for i in range(90):
        seed = seed * 48271 % 2147483647
        vals.append(seed % p)
    return vals[:45], vals[45:]


def sample(z, inds=(36,)):
    A = jac(z)
    d = int(A.det())
    if not d:
        return None
    adj = A.inv() * d
    out = [d]
    for k in inds:
        v = [0] * 5 + list(map(int, adj.tolist()[k]))
        # F and G have degree at most three in varying coordinates.
        # Their product's derivative hence has degree at most five.
        vals = []
        for s in (-3, -2, -1, 1, 2, 3):
            dA = jac([(a + s * b) % p for a, b in zip(z, v, strict=True)])
            C = adj * dA
            vals.append(sum(int(C[i, i]) for i in range(40)) % p)
        g = (
            sum(a * b for a, b in zip(vals, [-1, 9, -45, 45, -9, 1], strict=True))
            * pow(60, -1, p)
            % p
        )
        out.append(g)
    return out


def interpolate(ts, ys):
    poly = nmod_poly([], p)
    b = nmod_poly([1], p)
    for t, y in zip(ts, ys, strict=True):
        r = (y - int(poly(t))) * pow(int(b(t)), -1, p) % p
        poly += b * r
        b *= nmod_poly([-t, 1], p)
    return poly


def demo(seed=13, inds=(36,)):
    a, b = vectors(seed)
    weights = prefix_weights + kernel_weights
    m = 2 * weight - min(target_weights[j] for j in inds)
    xs = []
    samples = []
    for t in range(m + 32):
        z = [(u + v * pow(t, w, p)) % p for u, v, w in zip(a, b, weights, strict=True)]
        s = sample(z, inds)
        if s:
            xs.append(t)
            samples.append(s)
            if len(xs) >= m + 4:
                break
    assert len(xs) >= m + 1
    polys = [interpolate(xs, Y) for Y in zip(*samples, strict=True)]
    J = polys[0]
    D = J
    print("J weight", weight, "degree", J.degree(), "J(b)", jac(b).det())
    assert J.degree() == weight and int(J.leading_coefficient()) == int(jac(b).det())
    for k, O in zip(inds, polys[1:], strict=True):
        print(
            "probe",
            k,
            "output",
            rows[k],
            "degree",
            O.degree(),
            "bound",
            2 * weight - target_weights[k],
        )
        assert O.degree() <= 2 * weight - target_weights[k]
        D = D.gcd(O)
    print(
        "gcd degree",
        D.degree(),
        "factor degrees",
        [(q.degree(), j) for q, j in D.factor()[1]],
    )
    f = [
        nmod_poly([u] + [0] * (w - 1) + [v], p)
        for u, v, w in zip(a, b, weights, strict=True)
    ]
    d, e, u, v, w = f[:5]
    h = w - u * e - v * d + 2 * d * e
    print("h gcd", h.gcd(D).degree(), "repeated", J.gcd(J.derivative()).degree())
    if D.degree() <= 40:
        print("D", D)
    assert D.is_one()
    return J, D, h


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    from fractions import Fraction
    from math import prod

    print("weighted Bezout bound", Fraction(prod(target_weights), prod(kernel_weights)))
    demo()
    print("PASS")
