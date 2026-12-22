"""Full high map and three augmented determinants for the two-column construction."""

from flint import nmod_mat as Mat
from flint import nmod_poly as Poly

if not __debug__:
    raise RuntimeError("enable assertions")
p = 65537
X = Poly([0, 1], p)
s = X**64


def seed():
    a = 1
    z = []
    for _ in range(49):
        a = a * 48271 % 2147483647
        z.append((a % p) * X**0)
    return z


def value(z, mode=0):
    def mult(j, k):
        return sum(z[j + i] * X**l for i, l in enumerate(k))

    R = X**14 + mult(0, range(12, 0, -1))
    M = X**7 + mult(12, range(6, 0, -1))
    if mode == 1:
        M += s * X**8
    a, b, l = z[18:21]
    m1 = mult(21, range(12))
    m2 = mult(33, range(12))
    if mode == 2:
        m1 += s * z[32] * X**12
    if mode == 3:
        m2 += s * z[44] * X**12
    F1 = (R + a * M) ** 2 - m1
    F2 = (R + b * M) ** 2 - m2
    k = pow(int((b - a)[0]), -1, p)
    inv = k * (1 - s * int((b - a)[64]) * k)
    F = F1 + (l - a) * inv * (F2 - F1) + z[45] * R
    G = F1 + (-l - a) * inv * (F2 - F1) + z[46] * R
    return F * G + z[47] * R + z[48] * M


def column(q):
    return [int(q[i + 64]) for i in range(5, 55)]


if __name__ == "__main__":
    z = seed()
    a, b, l = z[18:21]
    assert z[32] and z[44] and a != b and l and a * b + 2 * l * l
    rows = []
    for i in range(49):
        zz = z.copy()
        zz[i] += s
        rows.append(column(value(zz)))
    det = int(Mat([r[1:] for r in rows], p).det())
    checks = [int(Mat(rows + [column(value(z, mode))], p).det()) for mode in [1, 2, 3]]
    print("det J", det, "augmented", checks)
    assert det == 24264 and checks == [17329, 2770, 41355]
    print("PASS")
