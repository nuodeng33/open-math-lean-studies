"""Symbolic head identities in THREE-HEADS, no sampling of circuit parameters."""

from sympy.polys.domains import QQ
from sympy.polys.rings import ring

if not __debug__:
    raise RuntimeError("enable assertions")

(
    R,
    u,
    v,
    d,
    e,
    h,
    h4,
    h2,
    h1,
    b0,
    A,
    B,
    s,
    t,
    theta,
    m,
    n,
    b,
    g,
    f4,
    f2,
    f1,
    f0,
    _4,
    _6,
    _7,
    _8,
    _9,
    _10,
    _11,
    _12,
    _13,
) = ring(
    "u,v,d,e,h,h4,h2,h1,b0,A,B,s,t,theta,m,n,b,g,f4,f2,f1,f0,a4,a6,a7,a8,a9,a10,a11,a12,a13",
    QQ,
)
w = h + u * e + v * d - 2 * d * e


def series(*c):
    return [R(x) for x in c] + [R.zero] * (14 - len(c))


def add(*args):
    return [sum(r, R.zero) for r in zip(*args, strict=True)]


def scale(a, f):
    return [a * x for x in f]


def product(*args):
    c = series(1)
    for a in args:
        c = [sum((c[j] * a[i - j] for j in range(i + 1)), R.zero) for i in range(14)]
    return c


def shift(a, i):
    return [R.zero] * i + a[: 14 - i]


def inv(f):
    assert f[0] == 1
    c = [R.one]
    for i in range(1, 14):
        c.append(-sum((c[j] * f[i - j] for j in range(i)), R.zero))
    return c


H = series(1, 0, u, v, h4, w, h2, h1)
L = series(1, 0, d, e)
T = product(H, L)
psi = series(1, 0, u - d, v - e)
X2 = series(0, 0, 1)
move = add(scale(t, psi), scale(s, X2))
E = add(scale(b0, psi), series(0, 0, -A, -B))
R0 = add(H, shift(E, 4))
P = add(
    product(T, T),
    shift(scale(theta, product(T, H)), 4),
    shift(scale(m, product(H, H)), 8),
)
G = add(product(T, R0), shift(scale(n, product(H, H)), 4))
D = add(T, shift(scale(b, H), 4), shift(series(f4, 0, f2, f1, f0), 8))
N = product(D, add(P, shift(scale(g, G), 4)), G)
Q = product(N, inv(T), inv(T), inv(T), inv(H))
q = theta + g
c0 = b + q + n
assert Q[13] == h * (m + c0 * q - q * q + (c0 - theta) * n - n * n)
assert q == theta + g
T0 = add(T, shift(add(scale(c0, H), product(L, E)), 4))
assert all(Q[i] == T0[i] for i in (*range(8), 9))
assert product(P, inv(T))[13] == m * h
assert product(G, inv(T))[9] == n * h
print("PASS factor heads and the complete circle identity with arbitrary shifts")

# Free normalized target with compatible drops 2,3,5.
J = series(1, 0, 0, 0, _4, 0, _6, _7, _8, _9, _10, _11, _12, _13)
U = product(T, J)
H1 = add(H, shift(move, 4))
sH = product(H, inv(H1))
R1 = add(product(U, sH, sH, sH, sH), scale(-1, product(H1, L)))
R2 = add(U, scale(-1, T), shift(scale(-5, product(move, L)), 4))
assert all(R1[i] == R2[i] for i in (*range(8), 9))
base = product(U, move, inv(H))
for alpha, power in [(2, 3), (4, 10)]:
    term = product(U, *([sH] * alpha))
    assert term[13] == U[13] - alpha * base[9] - power * h * t**2
    if alpha == 2:
        assert product(term, inv(L))[9] == product(U, inv(L))[9]
print("PASS prefix variation and the two quadratic coefficients -3 and -10")
