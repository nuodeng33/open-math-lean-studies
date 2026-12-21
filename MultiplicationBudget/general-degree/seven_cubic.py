"""Dyadic integer certificate for a seven-product regular point at X^44 + X^3."""

from dyadic_chart import J0, J1, UNIT, Poly, linear, refine, verify

SEED = [
    -65964690842713992,
    -128394553317409248,
    49473518132035496,
    96295914988056944,
    -42677327501912584,
    111162279578060288,
    81895218063114400,
    -28935173855849588,
    -104877267096935472,
    87196198590623312,
    -23913857074710980,
    -98583097716114288,
    78389928495789680,
    -64206096464820160,
    54963552882450408,
    167504715163236128,
    104294613284890976,
    -36398153110143808,
    109327001044402624,
    -84180253433017312,
    -102016042990147280,
    22241777707210612,
    -51566442613401776,
    396389436565812288,
    380167975562840640,
    -26445337896715192,
    -6297720322317091,
    -80285151602995360,
    40730850794885584,
    -92932023410835616,
    -31782465011896904,
    49544048715001088,
    30165013192913032,
    189086796910909376,
    14241128741003650,
    54660523174112040,
    59337115571192264,
    -21728087466502912,
    99980917084270656,
    29574486631870268,
    -30853528011515352,
    97589953047661312,
    18858797995483012,
]


def power(i):
    return Poly([J0] * i + [J1])


def polar_pair(z):
    X, S, Q = [power(i) for i in (1, 2, 4)]
    L = Q + S * z[0] + X * z[1]
    H = power(8) + linear(z[2:8], [power(i) for i in (6, 5, 4, 3, 2, 1)])
    T = H * L
    V = [H, Q, S, X]
    M = T + linear(z[8:12], V)
    R = H + linear(z[12:15], V[1:])
    N = linear(z[15:19], V)
    K = linear(z[19:23], V)
    A = M * M - N * N + (R * R - K * K) * z[23]
    B = M * R - N * K
    return T, V, A, B


def chart(z):
    T, V, A, B = polar_pair(z)
    basis = [T] + V + [power(0)]
    F = A + B * z[24] + linear(z[25:31], basis)
    G = B + linear(z[31:37], basis)
    Y = F * G + linear(z[37:43], basis)
    # Remove the fixed centered slot and subtract the target cubic.
    # The artificial leading index 43 is used solely by the square verifier.
    if len(Y.c) != 45 or Y[43].d or Y[43].v.bound():
        raise ArithmeticError("centered degree identity")
    shifted = Y - power(3)
    return Poly(shifted.c[:43] + [Y[44]])


if __name__ == "__main__":
    seed = [v * UNIT // 10**17 for v in SEED]
    center = refine(chart, seed, 3)
    if center[23] - (UNIT >> 28) <= 3 * UNIT:
        raise ArithmeticError("squared spacing")
    print("Centered degree 44, positive squared spacing > 3")
    verify(chart, center, 28, 10, 150, 2)
    print("PASS")
