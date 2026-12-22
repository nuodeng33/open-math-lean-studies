"""Cross-check the degree 32 two-correction derivative by integer interpolation."""

from math import comb, factorial
from random import Random

from flint import arb, fmpz_poly, nmod_mat

from six_circle import evaluate


def coeff(c, basis):
    return sum((x * y for x, y in zip(c, basis, strict=True)), fmpz_poly([]))


X = fmpz_poly([0, 1])


def raw(z):
    u, v, w, h4, h2, h1, d, e = z[:8]
    H = X**8 + u * X**6 + v * X**5 + w * X**3 + h4 * X**4 + h2 * X**2 + h1 * X
    L = X**4 + d * X**2 + e * X
    E = [X**4, X**2, X, X**0]
    P = H * (L + z[15]) + coeff(z[16:19], E[:3])
    D = H + coeff(z[19:22], E[:3])
    F = P * D + H * (L * z[22] + z[23] + X * z[14]) + coeff(z[24:27], E[:3])
    G = L * (H + X * z[32]) + H * z[27] + coeff(z[28:32], E)
    return F * G + H * (L * z[8] + z[9]) + coeff(z[10:14], E)


def partials(z):
    n = 5
    den = factorial(n)
    weights = [(-1) ** (i + 1) * comb(n, i) * (den // i) for i in range(1, n + 1)]
    weights.insert(0, -sum(weights))
    parts = []
    for j in range(33):
        s = fmpz_poly([])
        for step, a in enumerate(weights):
            p = z[:]
            p[j] += step
            s += raw(p) * a
        f, r = divmod(s, fmpz_poly([den]))
        assert not r and f.degree() <= 30
        parts.append(f)
    return parts


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    gen = Random(311)
    for u in (1, -1):
        z = [u] + [gen.randrange(-3, 4) for _ in range(32)]
        Y, cols = evaluate(list(map(arb, z)))
        assert all(int(raw(z)[j]) == Y[j] for j in range(33))
        parts = partials(z)
        assert all(
            all(int(f[i]) == g[i] for i in range(33))
            for f, g in zip(parts[1:], cols, strict=True)
        )
        print("u", u, "all 32 columns agree")
    # At h=0, old charts and the two-correction surface must be distinguished.
    prime = 65537
    z = []
    seed = 198
    for _ in range(33):
        seed = (seed * 48271) % 2147483647
        z.append(seed % prime)
    u, v = z[:2]
    d, e = z[6:8]
    z[2] = (u * e + v * d - 2 * d * e) % prime
    hrow = [-e, -d, 1, 0, 0, 0, -v + 2 * e, -u + 2 * d] + [0] * 25
    part = partials(z)
    A = nmod_mat(
        [
            [int(f[i]) % prime for i in range(31)] + [t % prime]
            for f, t in zip(part, hrow, strict=True)
        ],
        prime,
    )
    assert A.rank() == 32
    print("extended B surface rank to (Y,h) at h=0 modulo", prime, A.rank())
    print("PASS")


if __name__ == "__main__":
    main()
