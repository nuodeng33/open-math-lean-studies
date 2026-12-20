"""TILTED-TEN.md. Independent exact checks of the changed cusp, python-flint."""

from fractions import Fraction
from functools import lru_cache

from flint import fmpq_mpoly_ctx

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

ctx = fmpq_mpoly_ctx.get(
    ("a", "B", "c", "v")
    + tuple(f"s{i}" for i in range(2, 16))
    + tuple(f"R{i}" for i in range(15, 4, -1))
)
a, b, c, v, *labels = ctx.gens()
one = ctx.constant(1)
zero = ctx.constant(0)
S = [one, zero] + labels[:14]
R = labels[14:]
tau = R[0]
d = [one, zero, a, b, c]


def root(coeff):
    h = [one]
    for i in range(1, len(coeff)):
        h.append((coeff[i] - sum((h[j] * h[i - j] for j in range(1, i)), zero)) / 2)
    return h


K = root(
    [
        sum((d[j] * S[i - j] for j in range(min(i, 4) + 1)), zero)
        - (v * R[i - 5] if i >= 5 else zero)
        for i in range(16)
    ]
)
for i in (11, 12, 13, 15):
    assert K[i].derivative(4 + 14 + i - 5) == -v / 2
    assert not any(K[i].degrees()[4 + 14 + i - 4 :])


def chart(f, exponent, odd):
    # The first four variable slots now stand for t, Y, z, w.
    ans = {}
    for m, coeff in f.to_dict().items():
        i = exponent - m[0] - m[1] - 2 * m[2] - 2 * m[3]
        assert i >= 0
        # r=t*w^2, W=1/w, Y=w*Yhat. Divide the odd rows by w.
        assert 2 * i + odd >= m[1] + m[3]
        ans[(i, *m[1:])] = coeff
    return ctx.from_dict(ans)


rows = [chart(K[i], n, i % 2) for i, n in zip((11, 12, 13, 15), (5, 6, 6, 7))]
initial = [zero, -2 * tau * v, one / 4, *ctx.gens()[3:]]
assert all(not f.compose(*initial) for f in rows)
q = tau * v
jac = [[f.derivative(j).compose(*initial) for j in (1, 2)] for f in rows]
assert jac == [
    [one / 32, 3 * q / 8],
    [zero, one / 32],
    [-one / 64, -q / 4],
    [one / 128, 5 * q / 32],
]
# Independent perturbation -D in row 2 and 3*(y*t-Y)*D/4 in row 4.
response = [-384 * q, 32 * one]
assert [i * response[0] + j * response[1] for i, j in jac] == [zero, one, -2 * q, 2 * q]
assert 2 * q - 3 * initial[1] / 4 == 7 * q / 2
print("Root pivots, both chart bounds and first tilt derivatives OK.")


def cusp():
    # Zero tilt and zero reciprocal corrections. Keep w arbitrary.
    init = [[initial[1]] + [zero] * 4, [initial[2]] + [zero] * 4]

    @lru_cache(None)
    def power(i, j, k):
        if not i and not j:
            return one if not k else zero
        r = int(not i)
        return sum(
            (init[r][l] * power(i - 1 + r, j - r, k - l) for l in range(k + 1)), zero
        )

    def coeff(f, k):
        out = zero
        for m, co in f.to_dict().items():
            if m[0] <= k:
                out += power(m[1], m[2], k - m[0]) * ctx.from_dict(
                    {(0, 0, 0, *m[3:]): co}
                )
        return out

    h9 = root([one] + [S[i] - 4 * v * R[i - 1] for i in range(1, 10)])[9]
    assert h9.degrees()[3] == 9
    assert h9.derivative(4 + 9 - 2) == one / 2
    assert h9.subs({3: 0}) == root(S[:10])[9]
    assert (
        ctx.from_dict({m: co for m, co in h9.to_dict().items() if m[3] == 9})
        == -2860 * q**9
    )
    for k in range(1, 5):
        init[1][k] = -32 * coeff(rows[1], k)
        power.cache_clear()
        init[0][k] = -32 * coeff(rows[0], k)
        power.cache_clear()
        lead = h9 / 4 if k == 4 else zero
        assert [coeff(f, k) for f in rows] == [zero, zero, lead, -lead / 2]
    print("Untilted jets through t^4 and h9 leading coefficient OK.")


def counts():
    # Powers of epsilon for (t,v)=(epsilon^3*T,epsilon^(-n)).
    poles = 0
    for n, index, roots, deriv in [(4, 0, 4, -8), (7, 9, 14, 28)]:
        w = 6 - n
        delta = 6 + 2 * w
        unit = 6 + 3 * w
        assert 12 + index * w == unit
        assert abs(2 + 2 * (index - 3)) == roots
        assert 2 * (2 + 2 * (index - 3)) == deriv
        if n == 4:
            assert min(15, delta + 3, 2 * delta, 18 + n) > unit
        else:
            r = 3 + 2 * w
            assert min(5 * r, delta + r, 2 * delta, 18 + n) > unit - w
        poles += roots * Fraction(2 * n - 3, n)
    assert poles == 27
    assert 44 + 2 + 4 + 14 == 40 + 3 + 12 + 9 == 64
    assert 40 * Fraction(9, 4) + 24 * 2 + 44 * 2 + 2 * 5 + poles == 263
    print("Two cusp scalings, orientation multipliers and degree 263 OK.")


if __name__ == "__main__":
    cusp()
    counts()
