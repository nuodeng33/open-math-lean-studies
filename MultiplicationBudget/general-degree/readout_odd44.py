"""Independent odd-row verification by coprime divisions in degree 44."""

from flint import fmpq as QQ
from flint import fmpq_poly as Poly
from flint import nmod_mat as Matrix
from flint import nmod_poly as Mod


def test_pair(P, Q, x, prime):
    assert P.degree() == 24 and Q.degree() == 20
    W = P * Q - x**44
    assert {i for i, p in enumerate(W.coeffs()) if p} <= {0, 4, 8, 12}
    gcd, ip, iq = P.xgcd(Q)
    assert gcd == 1
    cols = []
    for m, v, xi in [(1, 0, 0), (0, 1, 0), (0, 0, 1)]:
        Y = (
            (11 * m + 4 * v) * x**41
            + W[12] * (3 * m + v) * x**9
            + W[8] * (2 * m + v) * x**5
            + xi * x
        )
        U, V = Y * iq % P, Y * ip % Q
        assert U * Q + V * P == Y
        assert not any(U.coeffs()[::2]) and not any(V.coeffs()[::2])
        cols.append(
            [
                int(z)
                for z in (
                    U[23],
                    U[21] - 6 * m - 2 * v,
                    U[19],
                    U[17] - P[20] * (5 * m + 2 * v),
                    U[15],
                    U[7] - P[10] * (2 * m + v),
                    V[7] - Q[10] * (2 * m + v),
                )
            ]
        )
    assert Matrix(cols, prime).rank() == 3


def inverse_square_root(M, n, p):
    # Compute truncated M^(-1/2) in reverse variable by the logarithmic derivative.
    c = [1]
    for j in range(1, n + 1):
        c.append(
            -sum((2 * j - i) * M[i] * c[j - i] for i in range(1, min(len(M), j + 1)))
            * pow(2 * j, -1, p)
            % p
        )
    return c


def main():
    p = 103
    x = Mod([0, 1], p)
    z = x**4
    roots = [j for j in range(p) if (327680 * j**4 + 557568 * j**2 - 53361) % p == 0]
    assert len(roots) == 4
    co = inverse_square_root([1, 1], 5, p)
    for v in roots:
        u = -(256 * v * v + 231) * pow(1024 * v, -1, p) % p
        base = sum(co[j] * z ** (5 - j) for j in range(6)) + v * v * pow(2, -1, p)
        corr = x**6 * (v * z + u)
        test_pair((z + 1) * (base - corr), base + corr, x, p)
    p = 127
    x = Mod([0, 1], p)
    z = x**4
    M = z**3 + z**2 + 77 * z + 126
    co = inverse_square_root([1, 1, 77, 126], 4, p)
    base = sum(co[j] * z ** (4 - j) for j in range(5))
    E = (M * base**2)[24]
    placed = [j for j in range(p) if not M % (z + j)]
    signed = [j for j in range(p) if (j * j - int(E)) % p == 0]
    assert len(placed) == 3 and len(signed) == 2
    for r in placed:
        for w in signed:
            corr = x**6 * w
            test_pair((M // (z + r)) * (base - corr), (z + r) * (base + corr), x, p)
    print("Coprime modular pairs and residual rank three at all ten placements checked")
    x = Poly([0, 1])
    P = x**4 * (x**20 - 2 * x**10 + 2)
    Q = x**20 + 2 * x**10 + 2
    gcd, ip, iq = P.xgcd(Q)
    assert gcd == 1
    for m, v, beta in [(1, 0, 0), (0, 1, 0), (0, 0, 1)]:
        Y = (11 * m + 4 * v) * x**41 + 4 * (m + beta) * x
        U, V = Y * iq % P, Y * ip % Q
        assert U * Q + V * P == Y
        assert U[21] == 6 * m + 2 * v + QQ(beta, 2)
        assert V[7] == 5 * m + 2 * v - QQ(beta, 2)
    print("Real ten-orbit rows checked at j=2, c=2")
    print("PASS")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    main()
