"""Six-product C chart in the coordinates of CUBIC-LINE.md."""

from dyadic_chart import UNIT, Poly, linear, refine, verify
from seven_cubic import power

SEED = [
    57579902933624136,
    -68961344964586768,
    -38386601955749424,
    45974229976391176,
    -4317369818253375,
    -44119861658145280,
    -7602373985250210,
    11083132458565032,
    6495640458967807,
    -36779235506353704,
    52673666733507840,
    -5664339034060147,
    55218248900917464,
    86253590506893056,
    53435693277915272,
    4626569626379203,
    -119311474181137184,
    -27115829273939236,
    1798243135626009,
    -31707219523966672,
    52776621790229296,
    39123574342170528,
    -78842854807217344,
    131840430483424640,
    89339299909799392,
    134580435493432704,
    168872586283747712,
    -93090174189444992,
    2327582110398871,
    10985497835286862,
    0,
]


def chart(z):
    X, S, Q = [power(i) for i in (1, 2, 4)]
    L = Q + S * z[0] + X * z[1]
    H = power(8) + linear(z[2:8], [power(i) for i in (6, 5, 4, 3, 2, 1)])
    T = H * L
    V = [H, Q, S, X]
    M = T + linear(z[8:12], V)
    R = H + linear(z[12:15], V[1:])
    N = linear(z[15:19], V)
    Z = (M + N) * (M - N) + linear(z[20:25], [T] + V)
    Y = Z * (R + power(0) * z[19]) + linear(z[25:31], [T] + V + [power(0)])
    if len(Y.c) != 33 or Y[31].d or Y[31].v.bound():
        raise ArithmeticError("centered degree identity")
    shifted = Y - power(3)
    return Poly(shifted.c[:31] + [Y[32]])


if __name__ == "__main__":
    center = refine(chart, [v * UNIT // 10**17 for v in SEED], 3)
    print("Centered degree 32")
    verify(chart, center, 23, 7, 150, 2)
    print("PASS")
