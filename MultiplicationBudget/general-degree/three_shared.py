"""Three linked obstructions.  Exact centered heads and six-gate pair guards."""

from sympy import Matrix, Poly, expand, symbols
from sympy import Rational as Q

if not __debug__:
    raise RuntimeError("enable assertions")
X, t = symbols("X t")
H = X**8 + X**6 + X**3
L = X**4
T = H * L
R = H + X**2 + X
A = T**2 - R**2 / 4
G = T * R + L * X**2
Y = A * G
N = T * Y


def rev(f, degree, count):
    p = Poly(f, X)
    assert p.degree() == degree
    return [p.nth(degree - i) for i in range(count)]


def divide(f, g, count):
    b = []
    for i in range(count):
        b.append(f[i] - sum(b[j] * g[i - j] for j in range(i)))
    return b


def sqrt_series(f):
    b = [Q(1)]
    for i in range(1, len(f)):
        b.append((f[i] - sum(b[j] * b[i - j] for j in range(1, i))) / 2)
    return b


p = 1 + t**2
aa, bb, cc, dd, ee = 2 * p, 2 * p, -4 * t, 0, 2 * p
Delta = -bb
NN = -dd
WW = bb * cc - aa * dd
assert expand(p * NN**2 - WW * Delta + 16 * t * p**2) == 0
assert expand((2 * p * ee - aa * bb) * Delta + 2 * p * WW + 16 * t * p**2) == 0
# Square coordinate equality modulo the old space.
base = [T, H, L, X**2, X, 1]


def reduced(f):
    for b in base:
        f = expand(f - Poly(f, X).nth(Poly(b, X).degree()) * b)
    return expand(f)


Qclass = p * H**2 + aa * H * X**2 + bb * H * X + cc * L * X**2 + dd * L * X + ee * X**3
assert reduced((t * R) ** 2 - 4 * (A + t * G - T**2 - t * T * R) - Qclass) == 0
print("Square pencil and the two cubics: -16*t*(1+t^2)^2")
f, g = rev(A, 24, 12), rev(G, 20, 12)
a, b, c, d, i, j = divide(f, g, 12)[6:12]
assert (a, b, c, d, i, j) == (-1, -1, Q(3, 4), 1, -1, 0)
alpha, beta = -d / (2 * b), -d / (2 * a)
q = [Q(1), Q(0), alpha, beta] + [Q(0)] * 8
z = sqrt_series(divide(g, q, 10))
k = z[9]
m = -divide(z, q, 6)[5] / 2
det = Matrix(
    [
        [a, 1 - alpha, i + alpha * c + beta * b],
        [b, -beta, j + alpha * d + beta * c],
        [m, 0, k],
    ]
).det()
assert (k, m, det) == (-Q(125, 512), -Q(19, 32), -Q(87, 512))
print("Pair guards:", (a, b, c, d, i, j), alpha, beta, k, m, det)
for degree, f0 in [(32, A * H), (44, Y), (56, N)]:
    print(degree, rev(f0, degree, 6))
    assert rev(f0, degree, 6)[1::2] == [0, 0, (degree + 4) // 12]
assert expand((L + X**2 - X) * (L + X) + X**2 - H) == 0
P7 = G * T
assert rev(P7 * H**2 - A**2, 46, 1) == [1]
assert rev(P7 - A * R - A / 4, 22, 2) == [Q(1, 4), 0]
print("Nested tower conflicts at 46 and 22 verified exactly.")
print("All exact identities passed.")
