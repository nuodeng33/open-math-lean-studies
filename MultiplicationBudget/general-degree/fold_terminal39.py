"""The last factor and two middle directions on the fold of history 39."""

from critical_39 import a, chart, fl, slots
from critical_39 import prime as p

if not __debug__:
    raise RuntimeError("enable assertions")


def mat(rows):
    return fl.nmod_mat(rows, p)


def pol(cs):
    return fl.nmod_poly(cs, p)


X = pol([0, 1])
z = a.copy()
z[48], z[50] = 0, 53596
J, Y = chart(z)
K, dim = J.transpose().nullspace()
assert dim == 1 and K[0, 0]
k = mat([[int(K[j, 0] / K[0, 0]) for j in range(51)]])


def shift(i):
    u = z.copy()
    u[i] += 1
    return chart(u)[0] - J


D1, D2 = shift(42), shift(50)
border = mat(J.tolist()[1:] + (k * D2).tolist()).inv()
ks, cs = [k], [0]
for i in range(1, 3):
    r = -(ks[-1] * D1)
    for j in range(1, i):
        r -= cs[j] * (ks[i - j] * D2)
    delta = (r * border).tolist()[0]
    cs.append(int(delta[-1]))
    ks.append(mat([[0] + delta[:-1]]))
assert (cs[1] + z[43]) % p == 52488 and cs[2] == 52709
print("Tangent T coefficient 1. Linear and quadratic H coefficients:", 52488, 52709)

H = X**8 + z[2] * X**6 + z[3] * X**5 + z[5] * X**3
T = (
    X**12
    + (z[2] + z[0]) * X**10
    + (z[3] + z[1]) * X**9
    + (z[5] + z[2] * z[1] + z[3] * z[0]) * X**7
    + z[4] * X**6
    + z[6] * X**5
    + z[7] * X**3
)
E = [X**4, X**2, X, X**0]
U = [H, *E]
V = [T, *U]


def lin(i, W):
    return sum(z[j] * v for j, v in enumerate(W, i))


D0 = T + lin(43, U[:4])
d = z[47]
D = D0 + d
B = [x * y for i, x in enumerate(V) for y in V[i:]]
assert mat([[int(v[i]) for v in B] for i in range(25)]).rank() == 17


def test(W, r):
    return mat([k.tolist()[0] for k in ks[:r]]) * mat(
        [[int(w[i]) for w in W] for i in slots]
    )


def stack(ms):
    return mat([row for m in ms for row in m.tolist()])


assert stack([test([v * u for u in U[:4]], 1) for v in V]).rank() == 4
assert not test([v * D for v in V], 3).rank()

# Cubic interpolation, including an independent check on the vanishing last coefficient.
inv = mat([[pow(i, j, p) for j in range(4)] for i in range(4)]).inv()
Q = test([Y // (D0 + i) for i in range(4)], 3) * inv.transpose()
r0, r1, r2 = [pol(row) for row in Q.tolist()]
assert r0.degree() == r1.degree() == 2 and r0.gcd(r1) == X - d
assert not r2(d)
print("Constant-shift tests", r0, r1, "gcd", r0.gcd(r1))

ranks = [
    stack([test(B, r)] + [test([D * u * w for w in B], r) for u in V]).rank()
    for r in range(1, 4)
]
assert ranks == [7, 14, 14]
M = T + lin(8, U[:4])
R = H + lin(12, E[:3])
N = lin(15, U[:4])
K = lin(19, U[:4])
A0 = M * M - N * N + z[23] * (R * R - K * K)
B0 = M * R - N * K
F = A0 + z[24] * B0 + lin(25, V)
G = B0 + lin(31, V)
assert not test([F, G] + [D * u * v for u in V for v in [F, G]], 3).rank()
last = [D * u for u in V] + [A0, B0, H]
assert mat([[int(v[i]) for v in last] for i in slots]).rank() == 9
print("Ranks of the terminal tests", ranks)
