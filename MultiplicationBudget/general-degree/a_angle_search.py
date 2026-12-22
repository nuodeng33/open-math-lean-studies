"""Floating discovery only, no role in the interval proof."""

from pathlib import Path

import numpy as np

raw = (
    np.array(
        [
            31051531508861556,
            -23735543954407100,
            -37192298332045744,
            -8763994034835673,
            -33389995265450656,
            -17455600386212926,
            820881420015278,
            19191916705696520,
            8763994034835673,
            -7906788257729825,
            4978849796866781,
            2701909347396744,
            3323673792204531,
            1956018713534614,
            -4825987414589575,
            2730035900447469,
            453588466057653,
            -2109118336374852,
            -3317768703972186,
            7395479524109481,
            5612148740693680,
            2709232812464732,
            11531917867702402,
            10000000000000000,
            -11646586613726086,
            -5018756499842780,
            6292016862112725,
        ],
        dtype=float,
    )
    / 1e16
)
weights = np.array(
    [
        2,
        3,
        5,
        2,
        3,
        6,
        7,
        9,
        2,
        3,
        4,
        4,
        8,
        10,
        11,
        12,
        13,
        14,
        15,
        16,
        4,
        8,
        12,
        14,
        15,
        20,
        24,
    ]
)
pows = (weights - 3 * (weights % 2)) // 2
beta = 2 * (raw[4] + raw[9])
po = raw * raw[20] ** (-pows / 2)


def reduce_a(z, infh=False):
    h, B, chi, d, f, t, u, _v, a, _b, om, _al = z[:12]
    q, j, k, _l, _m, r12, r8 = z[20:]
    assert abs(q - 1) < 1e-4
    g = chi + h * (f - 2 * B) + d * B
    x = t + j * h
    y = u + j * B
    sigma = r8 - r12 * j
    return np.array(
        [
            1 / h if infh else h,
            B,
            d,
            j,
            x,
            f,
            g,
            y,
            a,
            (om - j) * h if infh else om,
            sigma * h if infh else sigma,
            k,
        ]
    )


def evaluate(z, infh):
    val = z[:, None] + 1e-24j * np.eye(13)
    h, B, d, j, x, f, G7, y, a, om, sigma, k4, beta = val
    if infh:
        sigH = sigma
        lH = om
        sigC = sigma * (h * (G7 - d * B) + 2 * B - f)
        lC = om * (h * (G7 - d * B) + 2 * B - f)
        sigma = sigma * h
        om = j + om * h
    else:
        C = G7 - d * B + h * (2 * B - f)
        sigH = sigma * h
        lH = (om - j) * h
        sigC = sigma * C
        lC = (om - j) * C
    b = beta / 2 - f
    U = 2 * (d + a)
    V = 2 * (G7 + a * f + b * d) + U * (f + b)
    M = [0] * 8 + [1]
    D = [0, 0, k4, x, j, d, 1]

    def c(L, R, j):
        return sum(
            [
                L[i] * R[j - i]
                for i in range(max(0, j - len(R) + 1), min(j + 1, len(L)))
            ],
            0,
        )

    for i in reversed(range(8)):
        M[i] = (c(D, D, i + 8) - c(M, M, i + 8) + (U if i == 7 else 0)) * 0.5
    alpha = M[6] - d * a - om
    E = [M[5] - x - lH - om * a - alpha * d]
    D[1] = (c(M, M, 7) - c(D, D, 7)) * 0.5
    D[0] = (c(M, M, 6) - c(D, D, 6)) * 0.5
    E.extend(
        [
            c(M, M, 5) - c(D, D, 5),
            c(M, M, 4) - c(D, D, 4) + sigma,
            c(M, M, 3) - c(D, D, 3) + sigH,
        ]
    )
    N = [0] * 7
    L = [0, 0, y, G7, f]
    for i in reversed(range(7)):
        N[i] = (
            c(D, L, i + 8)
            - c(M, N, i + 8)
            + (beta * 0.5 if i == 6 else V * 0.5 if i == 5 else 0)
        )
    L[1] = c(M, N, 7) - c(D, L, 7)
    L[0] = c(M, N, 6) - c(D, L, 6)
    E.extend(
        [
            N[4] - y - (om - j) * B - a * G7 - b * om - alpha * f,
            N[3] - L[1] - lC - a * (y + (om - j) * B) - b * (x + lH) - alpha * G7,
        ]
    )
    E.extend(
        [
            c(M, N, i)
            - c(D, L, i)
            + (sigma * B * 0.5 if i == 2 else sigC * 0.5 if i == 1 else 0)
            for i in reversed(range(1, 6))
        ]
    )
    M = np.stack(E)
    return M[:, 0].real, M.imag * 1e24, U[0].real, V[0].real


odd = [1, 5, 6, 7, 12]


def homlift(xx):
    x = np.r_[xx, beta]
    x[odd] /= np.linalg.norm(x[odd])
    return x


def change(x, fr, to):
    x = x.copy()
    if (fr == 1 or to == 1) and fr == 1:
        x[9] = x[9] * x[0] + x[3]
        x[10] *= x[0]
        x[0] = 1 / x[0]

    if to == 1:
        x[9] = (x[9] - x[3]) * x[0]
        x[10] *= x[0]
        x[0] = 1 / x[0]
    return x


def rr(x, form):
    y, J, u, v = evaluate(x, form)
    q = np.zeros(13)
    q[odd] = x[odd]
    return np.r_[y, (q @ q - 1) / 2], np.vstack([J, q]), u * x[12], v * beta


def trajectory(x, sgn, N=1100, show=False):
    x = x.copy()
    tangent = None
    st = 0.035
    form = 0
    out = []
    for i in range(N):
        to = form
        if form == 0:
            if abs(x[0]) > 8:
                to = 1

        elif form == 1 and abs(x[0]) > 0.26:
            to = 0

        if form != to:
            if tangent is not None:
                tangent = (
                    change(x + tangent * 1e-5, form, to)
                    - change(x - tangent * 1e-5, form, to)
                ) / (2e-5)
            x = change(x, form, to)
            form = to
        _r, J, u, v = rr(x, form)
        w = 1.0 + abs(x)
        Jw = J * w
        row = 1 / (np.max(abs(Jw), axis=1) + 1e-30)
        A = row[:, None] * Jw
        _, S, V = np.linalg.svd(A)
        t = V[-1]
        if tangent is None:
            t *= sgn * np.sign(t[8] * w[8] + t[2] * w[2])
        else:
            t *= np.sign(t @ (tangent / w))
        tangent = t * w
        out.append([x.copy(), u, v, tangent.copy(), S[-1], form])
        if show and i % 100 == 0:
            print(
                i,
                form,
                "angle",
                np.arctan2(u, v),
                "min",
                S[-1],
                "U",
                u,
                "V",
                v,
                "max",
                max(abs(x)),
            )
        if max(abs(x)) > 30000 or st < 1e-7:
            break
        while st > 1e-8:
            y = x + st * tangent
            z = y.copy()
            for j in range(8):
                h, D, *_ = rr(z, form)
                step = np.linalg.solve(
                    np.vstack([row[:, None] * D * w, t]),
                    np.r_[h * row, t @ ((z - y) / w)],
                )
                z -= w * step
                if max(abs(step)) < 1e-10:
                    break
            diff = np.linalg.norm((z - y) / w)
            if diff < 0.08 * st and max(abs(step)) < 1e-9:
                break
            st *= 0.35
        if st <= 1e-8:
            break
        x = z
        st = min(st * 1.2, 0.055)
    return out


def convert(x):
    z = x.copy()
    z[odd] /= x[12]
    return z[:12]


def report():
    out = trajectory(homlift(reduce_a(po)), -1, 358)
    groups = [
        [
            163,
            166,
            167,
            169,
            170,
            171,
            172,
            173,
            175,
            178,
            181,
            184,
            187,
            190,
            191,
            193,
            194,
            195,
            196,
            199,
            202,
            205,
            208,
            211,
            214,
            217,
            220,
            223,
            226,
            229,
            232,
            235,
            238,
            241,
            244,
            247,
            250,
            253,
            256,
            259,
            262,
            264,
        ],
        [26, 27, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 41, 42],
        [344, 347, 348, 350, 351, 353, 354, 356, 357],
    ]
    printed = []
    for k, indices in enumerate(groups, 1):
        for i in indices:
            x, _u, _v, t, _S, f = out[i]
            assert f == 0
            z = convert(x)
            dx = (convert(x + 1e-6 * t) - convert(x - 1e-6 * t)) / 2e-6
            plane = dx / (1 + abs(z)) ** 2
            plane /= np.linalg.norm(plane)
            printed.append([k, *np.r_[z, plane]])
        print("arc", k, "pseudo-arclength indices", indices)
    tab = Path(__file__).with_name("a-angular-seeds.txt")
    raw = np.loadtxt(tab)
    raw[:, 1:] /= 1e14
    err = abs(raw - np.array(printed))
    print(
        "Largest discrepancies in position and normal",
        err[:, 1:13].max(),
        err[:, 13:].max(),
    )


if __name__ == "__main__":
    report()
