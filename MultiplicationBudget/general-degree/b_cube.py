"""Exact coefficient bounds and an interval box with tau as the twelfth variable."""

from fractions import Fraction as Q
from math import comb

from flint import arb, ctx

from b_cone import slots, system, weights
from b_cone_check import bound, jac

center = [
    94912285678734400,
    23126697104173184,
    -22044230599498152,
    7100609829651176,
    -1027200869661431,
    633941002041726720,
    -383197643538482688,
    -1568353397969628928,
    -291990651156898176,
    -182076707284924288,
    3074084808477456384,
    -43599222870,
]
radii = [
    68824535427,
    61786681304,
    31873727175,
    9527236430,
    1296139774,
    565558726349,
    77169789608,
    202648171944,
    4147248339073,
    3076041347809,
    37203616673529,
    1818900,
]


def tau_system(x, args, rat):
    return system(x[:11] + [args[0]], args[1:25] + [x[-1], args[25]], rat=rat)


def limits():
    # After normalization to |gamma|=1, remaining even coefficient
    # bounds use R^2, and remaining odd ones use R^2 and R^3.
    D = Q(25, 3)
    assert D**3 > 24**2
    b = 5

    def upper(j):
        i = j // 2
        if j % 2 == 0:
            return D ** (16 - i) * (
                sum(Q(comb(k, i), 16 ** (k - i)) for k in range(i, 15))
                + Q((15 - i) * comb(16, i), 16 ** (16 - i))
            )
        return D ** (14 - i) * (
            24 * sum(Q(comb(k, i), 16 ** (k - i)) for k in range(i, 13))
            + Q((13 - i) * comb(14, i), 16 ** (14 - i))
        ) + b * comb(13, i) * (D / 16) ** (13 - i)

    bounds = [upper(j) for j in slots] + [Q(1), D / 16]
    assert len(bounds) == 26 and len(weights) == 26
    assert all(c < (9 * b) ** w for c, w in zip(bounds, weights, strict=True))
    R = Q(372, 100000)
    out = [b * R] + [bounds[j] * R ** weights[j] for j in [*range(24), 25]]
    return R, out


def ball(a):
    return arb(a.numerator) / a.denominator


def cusp():
    # R=1, t=sqrt(|Y29|)<=1/sqrt(24)<21/100, |Omega|=K/t.
    # Multiply each comparison by t to the row's weight.
    t = Q(21, 100)
    K = Q(5, 44)
    assert t * t * 24 > 1
    for j in slots:
        i = j // 2
        if j % 2 == 0:
            w = 16 - i
            value = (
                sum(Q(comb(m, i), 16 ** (m - i)) for m in range(i, 15))
                + Q((15 - i) * comb(16, i), 16**w)
            ) * t**w
        else:
            w = 14 - i
            value = sum(Q(comb(m, i), 16 ** (m - i)) for m in range(i, 13)) * t ** (
                w - 2
            )
            value += Q((13 - i) * comb(14, i), 16**w) * t**w
            value += Q(comb(13, i), 16 ** (13 - i)) * K * t ** (w - 1)
        assert value < (9 * K) ** w
    assert t**7 < (9 * K) ** 3 and t**8 / 16 < (9 * K) ** 4
    assert sum(32 - j for j in [30, *slots]) == 398
    frac2 = (Q(2, 3) * K) ** 2 / 24**3
    assert frac2 < Q(645, 10**6) ** 2
    assert frac2 * Q(398, 406) ** 2 < Q(632, 10**6) ** 2
    print("remaining width and volume bounds passed")


def certify():
    if not __debug__:
        raise RuntimeError("enable assertions")
    cusp()
    ctx.prec = 256
    R, eps = limits()
    x = [arb(a) / 10**18 for a in center]
    for _ in range(5):
        f, J, _ = jac(x, tau_system)
        x = [(v - u).mid() for v, u in zip(x, J.solve(f).entries(), strict=True)]
    _, J, A = jac(x, tau_system)
    C = J.inv().mid()
    assert 0 not in C.det()
    L = -(C * A).mid()
    view = [arb(k) / 10**15 for k in radii]
    bounds, cert = bound(x, list(map(ball, eps)), view, C, L, tau_system)
    assert all(r < 1 for r in cert)
    low = x[-1] - bounds[-1]
    high = x[-1] + bounds[-1]
    assert low > -(ball(R) ** 3) and high < -((arb(3) / 1000) ** 3)
    print("tau at center", x[-1].str(18))
    print("tau box", low.str(16), high.str(16))
    print("ratios", *[r.str(8) for r in cert])
    print("all 24 coefficient bounds, tau and kappa passed")
    print("PASS")


if __name__ == "__main__":
    certify()
