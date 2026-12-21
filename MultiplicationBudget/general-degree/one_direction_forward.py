"""Independent integer certificate with forward derivatives for ONE-DIRECTION."""

from dyadic_chart import UNIT, Poly, linear, refine, verify
from seven_cubic import power

SEED = (
    34294356686721860,
    37500000000000000,
    -25720767515041400,
    -2397815741368159,
    -22505671575661228,
    2868801250090158,
    -6561591960431529,
    22809856042503692,
    6114379931052179,
    4394614880087874,
    670323989164252,
    -17046468005382360,
    8081743008828710,
    116846730565801,
    2162421794182405,
    39682700634407144,
    -16338608955551446,
    9496904647311012,
    18608260853369052,
    3330467848956820,
    69775956014162,
    4166565509099222,
    1548278361909072,
    -408874566271136,
    668751654951078,
    461646767246873,
    233266404937996,
    102684820523766,
    102194865560306,
    10028287538482,
    29770174293944156,
    -2270695801377834,
    34462120608191,
    -84557704374563,
    -39479055217143,
    5039902580744,
    -123282125282,
    -53910348213,
    3814741739,
    -7263086900,
    -2491372549,
    -63612288,
    -287025289,
)


def chart(z):
    x, S, Q = [power(i) for i in (1, 2, 4)]
    U = [power(i) for i in (6, 5, 4, 3, 2, 1, 0)]
    L = Q - S / 2 + x * z[0]
    H = power(8) + linear(z[1:7], U[:6])
    T = H * L
    old = [H, Q, S, x]
    A = (T + linear(z[7:11], old)) * (T + linear(z[11:15], old))
    G = (T + H * z[15] + linear(z[16:23], U)) * H + linear(z[23:30], U)
    V = [T, *old, power(0)]
    Y = (A + G * z[30] + linear(z[31:37], V)) * G + linear(z[37:43], V)
    if len(Y.c) != 45 or Y[43].v.bound() or Y[43].d:
        raise ArithmeticError("centered degree 44 required")
    return Poly(Y.c[:43] + [Y[44]])


if __name__ == "__main__":
    center = refine(chart, [v * UNIT // 10**17 for v in SEED], 11)
    verify(chart, center, 100, 34, 160, 2)
    print("PASS")
