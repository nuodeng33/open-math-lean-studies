"""Arb checks of the numerical inequalities in the alternative high-degree proof."""

from flint import arb, ctx

if not __debug__:
    raise RuntimeError("enable assertions")

ctx.prec = 192
one = arb(1)
d = arb(10) ** 6
pi = arb.pi()


def H(x):
    return -x * x.log() - (one - x) * (one - x).log()


# Large-frequency endpoint.
assert (d / 3).log() > 12
assert arb(3) / 5 - arb(4).log() / 3 > arb(13) / 100
assert (arb(30) / 29) * (arb(4) / 3) * arb(2) ** (arb(2) / 5) < 2
assert 2 * (-arb(13) * 12 / 100).exp() < one / 2
assert (one / 3 + one / 12) / 20 < one / 47 and arb(47).log() > arb(15) / 4
assert arb(48).log() > arb(15) / 4
assert 2 * arb(-3).exp() < one / 4
assert (d + 1).log() / d < one / 1000
assert H(one / 200) < arb(32) / 1000
print("Harnack tail estimates verified.")
# Central-frequency endpoint.
budget = arb(26) / 100000
assert (pi * d * (d + 1) ** 2 / 2).log() / d < arb(42) / 10**6
assert one / 4606 + arb(42) / 10**6 < budget
assert budget < pi**2 / 128 / 280
small = one / 100
factor = ((3 * pi / 8 + small).sin() ** 2 + small.sinh() ** 2).sqrt()
assert factor < arb(93) / 100 and small.cosh() < arb(1001) / 1000
assert (
    budget + (279 * (arb(93) / 100).log() + (arb(1001) / 1000).log()) / 280
    < -arb(71) / 1000
)
assert one / 127 < small
assert -arb(71) / 1000 + arb(2).log() / d + one / 127 < -arb(62) / 1000
assert budget - pi**2 / 128 * (1 - one / 140) < -arb(75) / 1000
assert (arb(512) / 140).log() / 140 < one / 100
assert arb(2).log() / d < one / 1000
assert (one / (10 * pi)).log() - 1 > -arb(9) / 2
assert (one / 20).cos().log() > -arb(2) / 1000
assert (20 * pi).log() / d + arb(2) / 1000 + arb(9) / 280 < arb(35) / 1000
print("Central concentration, analytic box, Cauchy and Jensen margins verified.")
# Interior comparison at the first degree.
B = (192 * (d + 1) ** 3).log()
assert 1 + arb(4).log() / (arb(100) / 99).log() < 140
assert 2 * B < 94 and 122 < 9 * d / (32 * 48**2)
assert 140 * B < 6580 and 17578 < 9 * d / (32 * 16)
print("Interior endpoints verified at d=10^6. The proof gives monotonicity.")
print(
    "PASS: numerical margins only. The all-degree sign proof does not depend on them."
)
