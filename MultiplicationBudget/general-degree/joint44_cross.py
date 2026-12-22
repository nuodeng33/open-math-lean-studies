"""Independent exact interpolation for the marked 50 columns and the weak extra."""

from joint44_tangent import example, gauss

p = 1009
data = [i * i % 41 - 10 for i in range(1, 51)]


def vals(a, z):
    L = z**4 + a[0] * z**2 + a[1] * z
    H = z**8 + sum(a[j] * z ** (8 - j) for j in range(2, 8))
    T = H * L

    def free(k):
        return a[k] * H + a[k + 1] * z**4 + a[k + 2] * z**2 + a[k + 3] * z

    G = H**2 * (L + a[16]) + sum((H * a[17 + i] + a[24 + i]) * z**i for i in range(7))
    F = (
        (T + free(8)) * (T + free(12))
        + a[31] * G
        + a[32] * T
        + free(33)
        + a[37]
        + a[50] * z**5
    )
    Y = F * G + a[38] * T + free(39)
    S = F + a[43] * G + a[44] * T + free(45) + a[49]
    return (Y, S)


def compute(i, j, z):
    return vals([x + j * (i == k) for k, x in enumerate(data + [0])], z)


def derivative(i, z):
    return [
        (w - 8 * x + 8 * y - q) * pow(12, -1, p) % p
        for w, x, y, q in zip(*(compute(i, k, z) for k in [-2, -1, 1, 2]), strict=True)
    ]


A = example(data, True)[0]
for i, row in enumerate(A):
    table = [[pow(z, k, p) for k in range(45)] + derivative(i, z) for z in range(45)]
    M = gauss(table, p)[0]
    target = [u[-2] for u in M[1:43]] + [u[-1] for u in M[:23]]
    assert target == [v % p for v in row], i
print("All 51 columns match independent finite differences and interpolation mod 1009.")
