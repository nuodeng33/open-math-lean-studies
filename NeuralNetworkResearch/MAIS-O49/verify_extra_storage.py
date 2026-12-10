"""Exact singleton losses for the biased three-feature O49 comparison."""
from fractions import Fraction as F


def solo_loss(weight, bias, target):
    """Integrate (target*x - max(weight*x+bias, 0))**2 on the unit interval."""
    cuts = [F(0), F(1)]
    if weight and 0 < -bias / weight < 1:
        cuts.insert(1, -bias / weight)
    value = F(0)
    for lo, hi in zip(cuts, cuts[1:]):
        active = weight * (lo + hi) / 2 + bias > 0
        slope = target - weight if active else target
        offset = -bias if active else F(0)
        value += slope**2 * (hi**3 - lo**3) / 3
        value += slope * offset * (hi**2 - lo**2)
        value += offset**2 * (hi - lo)
    return value


a, c, neg = F(12, 13), F(5, 13), F(-1)
d = c * (a-c) / 4
gamma = (c * (a-c))**2 / 8
assert a*a + c*c == 1 and d == F(35, 676)
ws = [a, c, neg]


def risk_sum(first_bias):
    return sum(solo_loss(w * u, first_bias if i == 0 else F(0), int(i == j))
               for i, w in enumerate(ws) for j, u in enumerate(ws))


assert risk_sum(F(0)) == F(1, 3)
assert risk_sum(-d) < F(1, 3) - gamma
assert a * (a + c) == F(204, 169) < F(5, 4)
assert c * (a + c) == F(85, 169) < 1
q = F(1, 10000)
assert gamma*q - F(49, 4)*q*q > 0
print("singleton sum at zero bias:", risk_sum(F(0)))
print("singleton sum at optimized trial bias:", risk_sum(-d))
print("guaranteed leading gap:", gamma)
print("certified gap for n=1 at q=1/10000:", gamma*q - F(49, 4)*q*q)

