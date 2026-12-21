"""Check the six two-term lifts using both raw real products in ball arithmetic."""

from flint import arb, arb_mat, ctx

from collapsed_flags import SEEDS
from seven_cubic_reverse import evaluate


def adjusted(z, d, sign):
    y, j = evaluate(z)
    y[3, 0] += 1
    y[d, 0] -= sign
    return y, j


def check(key, seed):
    m, d, sign = map(int, key.split(":"))
    n = len(seed)
    assert n == 12 * m - 41
    z = [arb(v) / 10**17 for v in seed]
    for _ in range(4):
        y, j = adjusted(z, d, sign)
        err = j.inv() * y
        z = [(a - err[i, 0]).mid() for i, a in enumerate(z)]
    y, j = adjusted(z, d, sign)
    b = j.inv()
    zbox = [a + arb(0, arb(2) ** -78) for a in z]
    assert zbox[23] > arb(2) ** -5
    _, der = evaluate(zbox)
    err = b * y
    defect = arb_mat([[int(i == k) for i in range(n)] for k in range(n)]) - b * der
    for i in range(n):
        assert sum(abs(b[i, l]) for l in range(n)) < 2**26
        assert abs(err[i, 0]) < arb(2) ** -145
        assert sum(abs(defect[i, l]) for l in range(n)) < arb(2) ** -2
    print(
        "budget",
        m,
        "degree",
        n + 1,
        "lower",
        d,
        "sign",
        sign,
        "both real products, reverse Jacobian OK",
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    ctx.prec = 288
    for key, v in sorted(SEEDS.items()):
        check(key, v)
    print("PASS")
