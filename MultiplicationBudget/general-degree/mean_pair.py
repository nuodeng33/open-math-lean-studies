"""Check the two residue loci and rational reconstruction in MEAN-PAIR.md."""

from sympy import Matrix, Poly, Rational, cancel, expand, symbols

if not __debug__:
    raise RuntimeError("enable assertions")

X = symbols("X")
u, v, w, d, e, a, b, z, mu = symbols("u v w d e a b z mu")
D8, D6, D5, D4, D3, D2, D1, D0 = symbols("D8 D6 D5 D4 D3 D2 D1 D0")
H = X**8 + u * X**6 + v * X**5 + w * X**3
L = X**4 + d * X**2 + e * X
phi = X**4 + a * X**2 + b * X
D = (
    H * L
    + D8 * X**8
    + D6 * X**6
    + D5 * X**5
    + D4 * X**4
    + D3 * X**3
    + D2 * X**2
    + D1 * X
    + D0
)
U = sum(x * X**i for i, x in zip([8, 6, 5, 4, 3, 2, 1, 0], symbols("U:8"), strict=True))
M = (D + z * H) * phi + (mu - z) * D + U


def at(f, i):
    return Poly(f, X).nth(i)


r = expand(M - D * (phi + mu))
assert at(r, 11) == 0
s, t, k = [at(D, i) for i in (10, 9, 7)]
r10, r9, r7 = [at(r, i) for i in (10, 9, 7)]
J = expand(r7 - (s - a) * r9 - (t - b) * r10)
Z = cancel(2 * r10 * r9 / J)
assert Z == z
A = cancel(s - a + r10 / Z)
B = cancel(t - b + r9 / Z)
W = cancel(k - A * (t - B) - B * (s - A))
assert (A, B, W) == (u, v, w)
print("Rational prefix from 16,12: z,u,v,w", Z, A, B, W)


def det(f):
    def col(g):
        return Matrix([at(g, i) - at(g, 8) * at(H, i) for i in (6, 5, 3)])

    return expand(Matrix.hstack(*(col(f * g) for g in (X**4, X**2, X))).det())


assert expand(det(L) + w - u * e - v * d + 2 * d * e) == 0
assert expand(det(phi) + w - u * b - v * a + 2 * a * b) == 0
print("Lower determinants", det(L), det(phi))


def residues(M, D):
    # Formal monic series at decreasing powers, through the last needed term.
    bp = [1]
    for i in range(1, 10):
        bp.append(
            expand(
                (at(M, 16 - i) - sum(bp[k] * bp[i - k] for k in range(1, i)))
                * Rational(1, 2)
            )
        )

    def quo(p, q):
        out = []
        for i in range(6):
            out.append(expand(p[i] - sum(out[k] * q[i - k] for k in range(i))))
        return out[-1]

    m = [at(M, 16 - i) for i in range(6)]
    n = [at(D, 12 - i) for i in range(6)]
    return quo(m, n), bp[9], quo(n, bp)


assert residues(X**16 + X**7, X**12)[:2] == (0, Rational(1, 2))
J = X**8 + X**3
assert residues(J**2, J * X**4) == (1, 0, 0)
m = sum(symbols(f"m{i}") * X**i for i in range(7, 15)) + X**16
n = sum(symbols(f"n{i}") * X**i for i in range(7, 11)) + X**12
R, B, C = residues(m, n)
assert residues(m - R * X**11, n)[0] == 0
assert residues(m - 2 * B * X**7, n - C * X**7)[1:] == (0, 0)
print("Separated loci and both corrections passed.")
