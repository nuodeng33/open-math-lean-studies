"""Degree 70 with nine real products, using two successive parallel pairs."""

from dyadic_chart import J0, J1, UNIT, Poly, linear, refine, verify

SEED = [
    0,
    150244614733385152,
    187235351285816736,
    -187235351285816736,
    0,
    -73876531469074832,
    -73876531469074832,
    0,
    -49367138602496672,
    80480626946793984,
    0,
    0,
    -44610001757004632,
    72820926501292608,
    0,
    -436981249486464576,
    0,
    0,
    -790538034950869632,
    0,
    0,
    -83454510501162160,
    417035591337399,
    0,
    152150554430107488,
    0,
    -53887549804410904,
    356547703573113152,
    0,
    255984695838638,
    0,
    -267526374495418912,
    0,
    0,
    -208521067161693888,
    0,
    -238356681556923360,
    0,
    0,
    646476813471772544,
    0,
    -28345444809923524,
    -311020159451237248,
    0,
    167492096749292160,
    0,
    0,
    144927240709037984,
    0,
    -687602540426035328,
    0,
    0,
    4411549365267868160,
    -85447732151510464,
    0,
    -3384010550145146880,
    0,
    4610289519488198656,
    -6202642766512244736,
    0,
    0,
    -2281641220314015232,
    257014156039875330048,
    0,
    -203395309274714701824,
    0,
    281124656155650293760,
    -225375122323242254336,
    0,
    0,
]


def base_and_registers(z):
    t, a, c, d, b, u, v = z[:7]
    one = Poly([J1])
    X = Poly([J0, J1])
    X2 = X * X
    Q = X2 * (X2 + X * t)
    R = X * (Q + X2 * (a + t * t)) - Q * t
    H0 = (R + Q * c + X * u) * (R + Q * d + X2 * b + X * v)
    H = H0 - R * H0[5] - Q * H0[4] - X2 * H0[2]
    W = [R, Q, X2, X]
    V = [H, *W]

    def reduced(B):
        for R0 in V:
            B = B - R0 * B[len(R0.c) - 1]
        return B

    U = linear(z[7:11], W)
    R0 = linear(z[11:15], W)
    R1 = linear(z[15:19], W)
    L = R + linear(z[19:22], W[1:])
    # The two stages use the sum and difference of two products each.
    # These expanded identities are only for the coefficient computation.
    B = H * H + (H * U + H * U) + reduced(U * U - R0 * R0 + (L * L - R1 * R1) * z[22])
    D = H * L + reduced(U * L - R0 * R1)
    V2 = [D, *V]
    V3 = [B, *V2]
    A = B + linear(z[23:29], V2)
    F = D * z[29] + linear(z[30:35], V)
    C = D + linear(z[35:40], V)
    J = H * (J1 - z[29]) + linear(z[40:44], W)
    P = A * C + F * J * z[44]
    E = A * J + F * C
    V4 = [E, *V3]
    M = P + linear(z[45:53], V4)
    N = E + linear(z[53:60], V3)
    Y = (M + N) * (M - N) + linear(z[60:70], [P, *V4, one])
    return Y, D, [*V, one], [P, E, B, *V, one]


def chart(z):
    return base_and_registers(z)[0]


if __name__ == "__main__":
    center = refine(chart, [v * UNIT // 10**17 for v in SEED], 3)
    if min(center[22], center[44]) - (UNIT >> 40) <= UNIT // 256:
        raise ArithmeticError("real splitting guard failed")
    print("both squared spacings > 1/256 on the box")
    verify(chart, center, 40, 13, 150, 2)
    print("PASS")
