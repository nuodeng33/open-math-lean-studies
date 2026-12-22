"""Off-diagonal derivative witnesses on the regular 44 and 56 cubic axes."""

import eight_cubic
import seven_cubic
from dyadic_chart import UNIT, Box, Jet, linear, refine, verify
from seven_cubic import polar_pair, power

if not __debug__:
    raise RuntimeError("enable assertions")

for mod, exp, gain in ((seven_cubic, 28, 10), (eight_cubic, 32, 9)):
    c = refine(mod.chart, [v * UNIT // 10**17 for v in mod.SEED], 3)
    verify(mod.chart, c, exp, gain, 150, 2)
    z = [Jet(Box(v, UNIT >> exp), {}) for v in c]
    T, V, A, B = polar_pair(z)
    if mod == seven_cubic:
        G = B + linear(z[31:37], [T, *V, power(0)])
        Q = G * G
    else:
        old = [*reversed(V), T, B, A]
        G = B + linear(z[30:35], old[:5]) + power(0) * z[41]
        D = T + linear(z[42:46], old[:4]) + power(0) * z[53]
        Q = D * G * G
    # The centering row is omitted from the square verifier, not from Q.
    assert len(Q.c) == len(c) - 2
    for x in (z[2].v, z[3].v, z[5].v, Q[3].v, z[23].v):
        assert x.c - x.r > UNIT // 8
    print(len(c) + 1, "lower bounds 1/8 on H6, H5, H3, Q3 and squared spacing")
print("PASS")
