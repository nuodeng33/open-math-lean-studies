"""Independent differential of the original split arms for the seven positions.

All derivatives use ordinary univariate products and the product rule.
The second prime need not give the roots in real order.
"""

from fractions import Fraction as Q
from itertools import combinations

from flint import nmod_mat as Mat
from flint import nmod_poly as Poly

q = 2065961
x = Poly([0, 1], q)
one = x**0
zero = x * 0


def inv(z):
    return pow(int(z), -1, q)


def rat(a, b=1):
    return a * inv(b) % q


def pencil(t):
    p = t * t + Q(4, 5) * (1 + t)
    a = t * (t + 2)
    c = -Q(55, 36) * p - (231458 + 11285 * t) * Q(1, 10**14)
    e = -Q(73, 36) * p + (2335 + 251471 * t) * Q(1, 10**14)
    d = Q(4, 3) * a * a - p * e
    return p, a, c, e, (d + p * c) ** 2 - a * a * d


def dot(v, w):
    return sum((x * a for a, x in zip(v, w, strict=True)), zero)


def plus(x, y, a=1):
    return [(u + a * v) % q for u, v in zip(x, y, strict=True)]


def cut(f, base):
    out = []
    for m in base:
        t = int(f[m.degree()])
        out.append(t)
        f -= m * t
    assert not f
    return out


j2 = inv(2)
j4 = inv(4)
sentinel = [2, 2, 6, 6, -4, rat(35, 2), 0, 4]
out = [-3, 1, 3, 4, -3, 1]
P = [3, 2, 0, 3]
W = [1, rat(11, 6), 1, 1]


def basis(z):
    d, e, a, b, f, g, h, i = z
    L = x**4 + d * x * x + e * x
    H = x**8 + a * x**6 + b * x**5 + f * x**4 + g * x**3 + h * x**2 + i * x
    return [H * L, H, L, x * x, x, one]


def central():
    V = basis(sentinel)
    T, H, L, S, X, _ = V

    # Construct the two factors by their classes at 0 and 1.
    def model(t):
        p, a, c, e, _ = (rat(a.numerator, a.denominator) for a in pencil(t))
        R = dot(plus(P, W, t), V[1:5])
        # Reduce R^2 in the six quotient directions by ordinary division.
        parts = [H**2, H * S, H * X, L * S, L * X, X**3]
        raw = R**2
        coeff = []
        for b in [
            parts[0],
            T,
            parts[1],
            parts[2],
            H,
            parts[3],
            parts[4],
            L,
            parts[5],
            S,
            X,
            one,
        ]:
            h = int(raw[b.degree()])
            raw -= h * b
            if b in parts:
                coeff.append(h)
        assert not raw
        return (
            T**2
            + T * R
            + j4
            * dot(
                plus(coeff, [p, 2 * a, 2 * a, 2 * c, 2 * c, rat(3 * e, 2)], -1), parts
            )
        )

    F = model(0) + dot([1, -1, 4, -2, 0, -2], V)
    G = model(1) - model(0) + dot([-3, 0, 4, -2, 0, -3], V)
    return V, F, G, F * G + dot(out, V)


def block(V, F, G, t):
    pi, a, c, e, f = pencil(t)
    assert rat(f.numerator, f.denominator) == 0
    w, s, l = [rat(n.numerator, n.denominator) for n in (pi, a, c)]
    assert s * w % q
    m = rat(s, w)
    z = rat(m * m * 2 - rat(3 * rat(e.numerator, e.denominator), 2 * w), rat(3, 2))
    b = rat(l + w * z, s)
    U = plus(P, W, t)
    Z = [1, b, m, m]
    J = V[0] + dot(U, V[1:5]) * j2
    K = dot(Z, V[1:5])
    r = cut(F + t * G - (J**2 - K**2 * rat(w, 4)), V)
    return U + [w, b, m, m] + r


def run(z, dz):
    V = basis(z[:8])
    T, H, L, *_ = V
    dL = dz[0] * x**2 + dz[1] * x
    dH = dot(dz[2:8], [x**k for k in [6, 5, 4, 3, 2, 1]])
    dT = dH * L + H * dL
    V1 = [dT, dH, dL, zero, zero, zero]

    def val(j):
        k = z[j : j + 14]
        dk = dz[j : j + 14]
        u, du = k[:4], dk[:4]
        s, ds = k[4], dk[4]
        a, b = [1] + k[5:8], [0] + dk[5:8]
        J = T + dot(u, V[1:5]) * j2
        K = dot(a, V[1:5])
        dJ = dT + (dot(du, V[1:5]) + dot(u, V1[1:5])) * j2
        dK = dot(b, V[1:5]) + dot(a, V1[1:5])
        Y = J * J - s * j4 * (K * K) + dot(k[8:], V)
        D = (
            2 * J * dJ
            - j4 * (ds * K * K + 2 * s * K * dK)
            + dot(dk[8:], V)
            + dot(k[8:], V1)
        )
        return Y, D

    y, dy = val(8)
    w, dw = val(22)
    g = (w - y) * inv(z[22] - z[8])
    dg = (dw - dy - (dz[22] - dz[8]) * g) * inv(z[22] - z[8])
    f = y - z[36] * g
    df = dy - dz[36] * g - z[36] * dg
    return f * g + dot(z[-6:], V), df * g + f * dg + dot(z[-6:], V1) + dot(dz[-6:], V)


def verify():
    assert all(q % i for i in range(2, 1501))
    centers = [Q(-6), Q(-6, 5), Q(-1), Q(-2, 5), Q(-2, 7), Q(2, 5), Q(2, 3)]
    for t in centers:
        l, r = t - Q(1, 2000), t + Q(1, 2000)
        assert pencil(l)[-1] * pencil(r)[-1] < 0
    print("Seven isolated real points, radius 1/2000")
    roots = [183349, 723401, 857834, 1461019, 1533943, 1634830, 2031901]
    V, F, G, Y = central()
    B = [block(V, F, G, t) for t in roots]
    normal = {}
    dets = []
    for i, j in combinations(range(7), 2):
        z = sentinel + B[i] + B[j] + [roots[i]] + out
        assert len(z) == 43
        cols = []
        for m in range(43):
            y, dy = run(z, [int(l == m) for l in range(43)])
            assert y == Y and dy.degree() <= 42
            cols.append([int(dy[h]) for h in range(43)])
        J = Mat(cols, q).transpose()
        dets.append(int(J.det()))
        assert dets[-1]
        full = J.inv()
        normal[i, j] = Mat([[full[a, b] for b in [3, 5, 6]] for a in [0, 1]], q)
    print("Direct determinants modulo", q, dets)
    triples = []
    for i, j, k in combinations(range(7), 3):
        rows = normal[i, j] - normal[i, k]
        assert rows.rank() == 1
        v = next(z for z in rows.tolist() if any(z))
        triples.append(((i, j, k), v))
    for (_, a), (_, b) in combinations(triples, 2):
        assert Mat([a, b], q).rank() == 2
    m = 0
    for (i, a), (j, b), (k, c) in combinations(triples, 3):
        u = Mat([a, b, c], q).rank() == 2
        assert u == (len(set(i + j + k)) == 4)
        m += int(u)
    assert m == 140
    print("Three-coordinate slice reproduced from actual program inverses")
    print("PASS")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    verify()
