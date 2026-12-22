"""Joint vertical charts with frozen rows 6..54. First-order structural witnesses."""

from flint import nmod_mat, nmod_poly

if not __debug__:
    raise RuntimeError("enable assertions")
p = 1009
X = nmod_poly([0, 1], p)
delta = X**64
one = X**0


def chart(z, directions):
    def add(k, basis):
        return sum(z[k + j] * a for j, a in enumerate(basis))

    r, a, b, c = z[:4]
    q, l, h = directions
    Q = X**3 + q * delta * X**4
    L = X**5 - r * X**4 + l * delta * X**6
    H = X**8 + a * X**7 + b * X**6 + c * X**4 + h * delta * X**9
    T = X**14 + add(4, [X**i for i in (12, 11, 10, 9, 7, 6, 4)])
    U = [H, L, Q, X**2, X]
    V = [T, *U, one]
    A = (T + add(11, U)) * (T + add(16, U))
    B = (T + add(21, U)) * (T + add(26, U))
    F = A + z[31] * (B - A) + add(33, V)
    G = A + z[32] * (B - A) + add(40, V)
    return F * G + z[47] * T + z[48] * H


def row(P):
    return [int(P[i + 64]) for i in range(6, 55)]


s = 1
z = []
for _ in range(49):
    s = s * 48271 % 2147483647
    z.append((s % p) * one)
rows = []
for i in range(49):
    w = z[:]
    w[i] += delta
    rows.append(row(chart(w, (0, 0, 0))))
M = nmod_mat(rows, p).transpose()
assert int(M.det()) == 843
base = chart(z, (0, 0, 0))
print("base rows 3,4,5", *[int(base[j]) for j in (3, 4, 5)])


def response(q, l, h, d):
    # d = D - N5^o
    P = chart(z, (q, l, h)) + l * d * delta * X**6
    rhs = nmod_mat([row(P)], p).transpose()
    change = M.solve(rhs)
    w = [v - int(change[j, 0]) * delta for j, v in enumerate(z)]
    r = int(z[0][0])
    dr = int(w[0][64])
    P = chart(w, (q, l, h)) + l * d * delta * X**6
    assert not any(row(P))
    return (int(P[4 + 64]) + r * int(P[5 + 64]) - d * dr) % p


def poly(q, l, h):
    s = [response(q, l, h, d) for d in range(3)]
    c2 = (s[2] - 2 * s[1] + s[0]) * pow(2, -1, p) % p
    return nmod_poly([s[0], s[1] - s[0] - c2, c2], p)


Q, L, H = (poly(*v) for v in [(1, 0, 0), (0, 1, 0), (0, 0, 1)])
print("Q,L,H", Q, L, H, "gcd(L,H)", L.gcd(H))
assert Q.degree() <= 1 and H.degree() == 1 and L.degree() == 2 and L.gcd(H) == one
for q, l, h in [(1, 0, -1), (1, -pow(2, -1, p), -1), (1, -pow(2, -1, p), -3)]:
    assert poly(q, l, h) == Q + l * L + h * H
print("PASS")
