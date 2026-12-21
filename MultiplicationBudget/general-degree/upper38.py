"""Exact scalar detector for history 38 at the genuine witness, mod 1009."""

from fifth_upper import P, det, diff, inv, lin, mul, output, plus, scale, setup
from inverse_jet import at, interp, rank, trim


def div(A, B, n=33):
    z = inv(B[0])
    q = []
    for j in range(n):
        x = A[j] if j < len(A) else 0
        q.append(
            (x - sum(B[k] * q[j - k] for k in range(1, min(j + 1, len(B))))) * z % P
        )
    return q


def scalar_data(w):
    H, T, V, A, _G, _basis, base = w
    H, T, A = (u[::-1] for u in (H, T, A))
    L = div(T, H, 5)
    h = div(H, L)[5]
    Y = [1, 0] + output(w, 38, None, 0)[::-1]
    # All series are now descending. S starts at degree 8, Q and K at 0.
    S = div(Y, mul(A, A))
    t = S[9] * inv(h) % P
    D = diff(S[:8], scale(t, [0] * 4 + div(H, L, 4)))[:8] + [0]
    assert t and t == (base[0] + base[1]) % P
    assert D == plus(H[::-1], lin(base[2:5], V[2:5]))[::-1]
    Q = div(diff(S, D), D)
    rho = div(A, mul(H, D))[9]
    assert rho
    a = div(mul(A, Q), H)[17]
    b = div(mul(A, Q, Q), H)[17]

    def determinant(mu):
        z = (a - mu * b * inv(t) ** 2 + 2 * mu**2 * inv(t) * h) * inv(rho) % P
        u = plus(D, [0] * 8 + [z])
        q = div(diff(S, u), u)
        K = []
        for i in range(33):
            K.append(
                (q[i] - mu * sum(K[j] * K[i - j] for j in range(1, i))) * inv(t) % P
            )
        F = mul(A, K)
        assert div(F, H)[17] == 0
        R = mul(F[25:32], plus([t], scale(2 * mu, K)))
        M = [mul(K, v[::-1])[len(v) : len(v) + 7] for v in V]
        if mu == base[0] * base[1] % P:
            assert z == base[5] and rank(M) == 6 and det(M + [R[:7]]) == 0
        return det(M + [R[:7]])

    assert determinant(base[0] * base[1] % P) == 0
    poly = trim(at(interp(22), [determinant(i) for i in range(23)]))
    assert len(poly) == 15 and poly[-1] == 505
    print("t rho", t, rho, "degree", len(poly) - 1, "coefficients", poly)


if __name__ == "__main__":
    scalar_data(setup())
