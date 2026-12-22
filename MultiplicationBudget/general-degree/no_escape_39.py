"""No compatible octic line through a general fold in history 39."""

from critical_39 import a, chart, fl, prime, slots

p = prime


def matrix(rows):
    return fl.nmod_mat(rows, p)


def column(a):
    return matrix([[u] for u in a])


def pol(coeffs):
    return fl.nmod_poly([int(c) for c in coeffs], p)


def vand(n):
    return matrix([[pow(i, j, p) for j in range(n)] for i in range(n)]).inv()


z = a.copy()
z[48], z[50] = 0, 53596
J, Y = chart(z)
v, r = J.nullspace()
l, s = J.transpose().nullspace()
assert r == s == 1
n = [int(v[i, 0] / v[50, 0]) for i in range(51)]
k = [int(l[i, 0] / l[0, 0]) for i in range(51)]


def dot(u, v):
    return sum(a * b for a, b in zip(u, v, strict=True)) % p


def plus(u, v):
    return [(a + b) % p for a, b in zip(u, v, strict=True)]


def coeff(Z):
    return [int(Z[i]) for i in slots]


inv = vand(12)


def second(v):
    ys = [chart([(z[i] + t * v[i]) % p for i in range(51)])[1] for t in range(12)]
    return coeff(sum(y * int(inv[2, j]) for j, y in enumerate(ys)))


def third(v, w):
    ys = [
        chart([(z[i] + t * v[i] + t * t * w[i]) % p for i in range(51)])[1]
        for t in range(23)
    ]
    return coeff(sum(y * int(inv23[3, j]) for j, y in enumerate(ys)))


inv23 = vand(23)
a2 = dot(k, second(n))
assert a2 == 45110
V0 = matrix([[0] * 50 + [1]] + J.tolist()[1:])
C = V0.inv()


def raw(tangent):
    return [int(w) for w in (C * column([0] + tangent[1:])).entries()]


def solve(tangent):
    v = raw(tangent)
    shift = (
        (dot(k, second(plus(n, v))) - dot(k, second(v)) - a2) * pow(2 * a2, -1, p) % p
    )
    return [(a - shift * b) % p for a, b in zip(v, n)]


A, B, C0 = map(int, [Y[54], Y[53], Y[51]])
k3, k5, k6, k8 = [k[slots.index(i)] for i in [3, 5, 6, 8]]
a0 = 9 * pow(4, -1, p) % p
b0 = (k6 - B * pow(4, -1, p)) % p
c0 = (k5 - A * pow(4, -1, p)) % p
d0 = (k8 + C0 * pow(5, -1, p) - 3 * A * B * pow(20, -1, p)) % p
print(a0, b0, c0, d0, "nonsing", (a0 * d0 - b0 * c0) % p)
assert (a0 * d0 - b0 * c0) % p


def eval_form(t):
    m = (c0 + a0 * t) % p
    x = t * m % p
    y = -(d0 + b0 * t) % p
    w = -(k8 * m + k6 * x + k5 * y) % p
    P = [0] * 51
    for i, x0 in zip([3, 5, 6, 8], [w, y, x, m]):
        P[slots.index(i)] = x0
    v = solve(P)
    assert J * column(v) == column(P)
    q = second(v)
    r = raw([-u for u in q])
    return (dot(k, q), dot(k, third(v, r)))


M = vand(7) * matrix([eval_form(t) for t in range(7)])
g, h = [pol(t) for t in M.transpose().tolist()]
print(g, h, g.gcd(h))
assert g.degree() == 4 and h.degree() == 6 and g.gcd(h).degree() == 0
