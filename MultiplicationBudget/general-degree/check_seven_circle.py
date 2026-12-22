"""Independent integer audit of the identity and Jacobian in seven_circle.py."""

from math import comb, factorial
from random import Random

from flint import arb, fmpz_poly

from seven_circle import evaluate

X = fmpz_poly([0, 1])
E = [X**i for i in (4, 2, 1, 0)]


def combination(z, start, basis):
    return sum((z[start + j] * w for j, w in enumerate(basis)), fmpz_poly([]))


def output(z, t):
    H = X**8 + X**6 + combination(z, 1, [X**i for i in (5, 3, 4, 2, 1)])
    L = X**4 + z[6] * X**2 + z[7] * X
    V = [H * L, H, *E]
    U = V[1:5]
    M = H * L + combination(z, 15, U)
    R = H + combination(z, 19, E[:-1])
    N = combination(z, 22, U)
    K = combination(z, 26, U)

    def gate(q):
        return (M + N + q * (R + K)) * (M - N + q * (R - K))

    plus, minus = gate(t), gate(-t)
    A = (plus + minus) // 2 + z[14] * H * X
    B = (plus - minus) // (4 * t) + z[44] * H * X
    F = A + z[31] * B + combination(z, 32, V)
    G = B + combination(z, 38, V)
    return F * G + combination(z, 8, V)


def main():
    rand = Random(7147)
    n = 9
    den = factorial(n)
    co = [(-1) ** (i + 1) * comb(n, i) * (den // i) for i in range(1, n + 1)]
    co.insert(0, -sum(co))
    for t in (2, 3):
        z = [rand.randrange(-3, 4) for _ in range(45)]
        z[30] = t * t
        y, cols = evaluate(list(map(arb, z)))
        target = output(z, t)
        assert target[44] == 1 and target[43] == 0
        assert all(y[i] == int(target[i]) for i in range(45))
        for j in range(1, 45):
            v = fmpz_poly([])
            for h, weight in enumerate(co):
                w = z[:]
                r = t
                if j == 30:
                    r += h
                    w[j] = r * r
                else:
                    w[j] += h
                v += weight * output(w, r)
            factor = den * (2 * t if j == 30 else 1)
            assert all(cols[j - 1][i] * factor == int(v[i]) for i in range(45))
        print("t =", t, "all 44 columns checked")
    print("PASS")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    main()
