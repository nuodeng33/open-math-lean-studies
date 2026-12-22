"""Independent forward-jet check of the history-56 reverse-mode evaluator.

Run beside sixth_paths.py. This checks the derivatives separately. Verifies all 55 columns of
the evaluator against eight raw products over exact rationals.
"""

from flint import arb, fmpq_poly

from sixth_paths import evaluate, upper_max

if not __debug__:
    raise RuntimeError("enable assertions")
X = fmpq_poly([0, 1])
one = X**0
D = X**64
S = X * X


def row(w, i):
    return w[i] * one + w[i + 64] * D


def truncate(w):
    return w.truncate(128)


def products(z):
    """Parameter 31 here is the real square root of the stored value."""

    def mix(i, B):
        return sum((z[i + j] * v for j, v in enumerate(B)), one * 0)

    t, u, a = z[:3]
    Q = S * (S + t * X)
    L = (Q + (u + t * t) * S) * (X - t) + t * (u + t * t) * S
    a2 = -t - a
    left = L + a * Q
    right = L + a2 * Q
    bsum = z[3] - row(left * right, 7)
    bdiff = one + (a2 - a) * (u + t * t)
    left += S * (bsum - bdiff) / 2
    right += S * (bsum + bdiff) / 2
    right += X * (z[4] - row(left * right, 6))

    def project(w):
        return truncate(w - row(w, 5) * L - row(w, 4) * Q - row(w, 2) * S)

    c = z[5] - row(project(left * right), 3)
    H = project((left + c * X) * (right - c * X))
    U = [L, Q, S, X]
    T = truncate((H + mix(6, U)) * (Q + mix(10, [S, X])))
    V = [H, *U]
    M = T + mix(12, V)
    R = H + mix(17, U)
    N = mix(21, V)
    K = mix(26, V)
    g = z[31]

    def full(s):
        A = M + s * R
        B = N + s * K
        return truncate((A + B) * (A - B))

    C = full(g)
    E = full(-g)
    P = (C + E) / 2
    gi = one / g[0] - D * g[64] / (g[0] ** 2)
    B = truncate((C - E) * gi / 4)
    W = [B, T, *V, one]
    F = P + mix(32, W)
    G = P + mix(40, W[:-1])
    return truncate(F * G + mix(47, W))


def check(d):
    v = [(k * k + 7 * k + 11 + d * k) % 11 - 5 for k in range(55)]
    v[31] = d
    x = [arb(a) for a in v]
    x[31] = arb(d * d)
    F, J = evaluate(x)
    for k in range(55):
        w = [i * one for i in v]
        w[k] += D
        Y = products(w)
        assert Y[56] == 1 and Y[55] == Y[120] == Y[119] == 0
        fac = 2 * d if k == 31 else 1
        for j in range(55):
            assert F[j, 0].is_exact() and F[j, 0].contains(Y[j])
            assert J[j, k].is_exact() and J[j, k].contains(Y[j + 64] / fac)
    print("sqrt kappa", d, "PASS 55 outputs and 3025 derivatives")


def size_bounds():
    v = 128
    E = 2 * (1 + v) + 2
    H = 1 + v + (2 * v + 3 * v * v) + 3 * v
    T = (H + v * E) * (1 + 3 * v)
    M = T + v * (H + E)
    R = H + v * E
    N = v * (H + E)
    P = M * M + N * N + v * (R * R + N * N)
    B = M * R + N * N
    W = B + T + H + E + 1
    Y = (P + v * W) ** 2 + v * W
    assert Y < 2**110
    print("l1 upper bound for complex z of sup norm 128:", Y, "<2^110")


if __name__ == "__main__":
    for d in (1, 2, 3):
        check(d)
    size_bounds()
    # Overlapping balls may fail both strong comparisons. Use only exact upper ends.
    assert upper_max([arb(1), abs(arb(0, 2))]) > arb("1.5")
    print("Overlapping input balls PASS")
