"""Check additional open conditions in the existing 56 cubic box."""

from flint import arb, arb_mat, ctx

from seven_cubic_reverse import SEED7, SEED8, evaluate

ctx.prec = 256
center = [arb(x) / 10**17 for x in SEED8]
for _ in range(4):
    res, der = evaluate(center)
    step = der.inv() * res
    center = [(u - step[i, 0]).mid() for i, u in enumerate(center)]
z = [x + arb(0, arb(2) ** (-29)) for x in center]
d, e, u, v, _, w = z[:6]
h = w - u * e - v * d + 2 * d * e
t = z[23].sqrt()
A = z[52] - z[53] * z[41]
B = z[51] - z[53] * z[40]


def read(sign):
    s = sign * t
    beta = A / 2 + B / (4 * s)

    def factors(k):
        a = z[8] + k * z[15] + s * (1 + k * z[19]) - z[45]
        p = z[9] + k * z[16] + s * (z[12] + k * z[20]) - z[44]
        x = z[10] + k * z[17] + s * (z[13] + k * z[21]) - z[43] - p * d
        y = z[11] + k * z[18] + s * (z[14] + k * z[22]) - z[42] - p * e
        return a, p, x, y

    a, p, x, y = factors(1)
    b, q, r, l = factors(-1)
    m = b / a
    A1 = x - p * (u - 2 * d)
    A2 = y - p * (v - 2 * e)
    guards = [beta, a, b, p, q - m * p, A1, A2]
    print("h and guards", sign, [float(g) for g in [h] + guards])
    assert all(abs(g) > 0 for g in [h] + guards)
    return a * b, a * r + b * x, a * l + b * y


mp, mm = read(1), read(-1)
det = mp[0] * mm[1] - mm[0] * mp[1]
assert abs(det) > 0
print("minor", float(det))
# Only H,T readouts matter for regularity. Correct the old 20,24 columns.
u = list(z[24:29])[::-1]
v = list(z[30:35])[::-1]
g = z[41]
f = z[40] - z[29] * g
w = [l - f * r - g * p for l, r, p in zip(list(z[35:40])[::-1], v, u)]
for mode in ("original", "quotient"):
    if mode == "quotient":
        w[0] += A
        w[1] += A * (2 * z[8] - z[45]) + B
    low = list(z[:24]) + [z[29]] + u + [f] + v + [g] + w + [arb(0)]
    _, mat = evaluate(low)
    mid = arb_mat([[mat[i, j].mid() for j in range(43)] for i in range(43)])
    unit = mid.inv() * mat
    err = max(sum(abs(unit[i, j] - (i == j)) for j in range(43)) for i in range(43))
    assert err < 1
    print(mode, "rank 43")

z7 = [arb(x) / 10**17 for x in SEED7]
for _ in range(4):
    res, der = evaluate(z7)
    step = der.inv() * res
    z7 = [(u - step[i, 0]).mid() for i, u in enumerate(z7)]
assert abs(z7[2]) > arb(2) ** -28
print("Nonzero lower octic row verified.")
