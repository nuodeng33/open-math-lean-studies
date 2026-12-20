"""Regular lifts across Y29=0. Exact extraction and contraction on seven variables."""

from fractions import Fraction
from itertools import pairwise
from math import prod

from flint import fmpq as Q
from flint import fmpq_mat as Mat
from flint import fmpq_mpoly_ctx
from radial_six import upstream

if not __debug__:
    raise RuntimeError("Enable assertions.")

ctx = fmpq_mpoly_ctx.get(("k", "U", "W", "L", "G", "q", "Y"))
k, U, W, L, G, q, Y = ctx.gens()
zero = ctx.constant(0)

# Input order x,y,z,b,w,Y. Only for getting a rational box centre.
SEEDS = (
    (
        ".00141746346603819",
        "-.748501320705427",
        "-.82512543560855",
        "-4.72054826435426",
        "42.1246289856174",
        "-.06659469809155",
    ),
    (
        "1583.94489243551",
        "-15.3756247651972",
        "46.6134360771397",
        "-.607248281196074",
        "64.2562728261414",
        "1.31205304976388",
    ),
    (
        ".10815479272766",
        ".370235336713704",
        ".0668168861484147",
        "-3.62612421505089",
        "1.25186367918311",
        "-2.62063857173458",
    ),
    (
        "1.27269217206030",
        ".593854965841382",
        "-.374971569149361",
        "-1.17363449665563",
        "2.88829863971512",
        "5.74245029985165",
    ),
    (
        "2.01896097798377",
        "1.04159078976247",
        ".0766374933804647",
        "-1.01293420265437",
        "4.66273984744840",
        "6.26649773683486",
    ),
    (
        ".533887868314083",
        ".371488819758849",
        ".0273169615076172",
        "6.77956671626465",
        ".386465729119791",
        "28.9539811564226",
    ),
    (
        ".0308602975749171",
        ".342714751221265",
        "-.00211332481023902",
        "-4.44732208428837",
        "6.1772713830765",
        "-2.06973072733263",
    ),
    (
        "1.48787699861151",
        ".585796391167069",
        "-.0806876117729226",
        "-.59917372891367",
        ".525909048914438",
        "6.72615416181137",
    ),
)


def principal():
    import a_shift_high as sh

    args = list(sh.ctx.gens())
    args[6] = (sh.S[14] - sh.a) / 4
    args[5] = (sh.S[13] - sh.b) / 4
    # Weights in the signed p parameter, including S13 of weight -1.
    wt = [4, 7, 5, 6, 12, -1, 1] + [0] * 13 + [-1] + [0] * 14

    weights = (
        [8, 14, 15, 12, 24, 3, 2]
        + [16 - i for i in range(15)]
        + [32 - i for i in range(3, 16)]
    )

    def take(f, top, odd=1):
        out = zero
        for m, c in f.compose(*args).terms():
            assert sum(a * b for a, b in zip(weights, m)) == 2 * top + 5 * odd
            n = sum(a * b for a, b in zip(m, wt))
            assert n <= top
            if n < top:
                continue
            assert all(not m[i] for i in range(7, len(m)) if i not in (18, 20))
            assert m[2] + m[5] + m[18] + m[20] == odd
            out += ctx.from_dict({(*m[:6], m[20]): c})
        return out

    rows = [
        take(f, n, int(i != 1))
        for i, (f, n) in enumerate(zip(sh.ee, (12, 19, 17, 18, 30, 30, 31)))
    ]
    assert rows[1].derivative(4) == 2 * U
    T = 1 + 3 * q / 4
    assert take(sh.T, 0) == T
    B = (12 - Y + 5 * q) / 64
    assert take(sh.B, 2) == B
    assert (
        rows[0]
        == 2 * U * W
        - T * L**2
        + k * B * L
        - T * k**3 / 4
        - (8 - Y + 3 * q) * k * k / 2048
    )
    H = T * L - k * B / 2
    assert take(sh.L, 6) == H
    m = H - q * U - W
    hp = 2 * U * W * T + 2 * m * (q * U + W) + 3 * m * m
    hl = 2 * U * W * T + m * H
    print("Seven rows, exact leading weights and the flag pivots checked.")
    return rows, [k, U, W, Y, m, hp, hl]


def matrix(F, x):
    return Mat([[f.derivative(i)(*x) for i in range(7)] for f in F])


def majorant(f, x):
    return sum((abs(c) * prod(a**j for a, j in zip(x, m)) for m, c in f.terms()), Q(0))


def centre(F, seed):
    a, b, c, r, w, y = [Q(str(Fraction(t))) for t in seed]
    x = [a / 256, a * c / 4096, a * w / 65536, a * b / 4096, Q(0), r, y]
    x[4] = -F[1](*x) / (2 * x[1])
    den = 10**100
    for _ in range(5):
        step = matrix(F, x).solve(Mat([[f(*x)] for f in F]))
        x = [Q(((v - step[i, 0]) * den).floor(), den) for i, v in enumerate(x)]
    return x


def check(F, guards, seed):
    x = centre(F, seed)
    r = Q(1, 10**53)
    bounds = [abs(a) + r for a in x]
    J = matrix(F, x)
    T = J.inv()
    step = T * Mat([[f(*x)] for f in F])
    assert max(abs(a) for a in step.entries()) < r / 4

    # Use exact monomial differences, not a bound on the two separate constants.
    def var(f):
        return majorant(f, bounds) - majorant(f, [abs(a) for a in x])

    errors = [sum(var(f.derivative(i)) for i in range(7)) for f in F]
    assert max(sum(abs(T[i, j]) * errors[j] for j in range(7)) for i in range(7)) < Q(
        1, 4
    )
    assert x[0] > 0
    assert all(abs(g(*x)) > var(g) for g in guards)
    assert abs(x[6] - Q(str(Fraction(seed[5])))) < Q(1, 1000)
    print(
        "1e6 Y floor",
        (x[6] * 10**6).floor(),
        "signs",
        ["+" if g(*x) > 0 else "-" for g in guards],
    )
    return x[6], "".join("+" if g(*x) > 0 else "-" for g in guards)


if __name__ == "__main__":
    upstream()
    F, guards = principal()
    found = [check(F, guards, seed) for seed in SEEDS]
    assert [(int((y * 10**6).floor()), signs) for y, signs in found] == [
        (-66595, "+-+---+"),
        (1312053, "+++++++"),
        (-2620639, "+++----"),
        (5742450, "+-++-+-"),
        (6266497, "++++--+"),
        (28953981, "++++---"),
        (-2069731, "+-+----"),
        (6726154, "+-++---"),
    ]
    yy = sorted(y for y, signs in found)
    assert min(b - a for a, b in pairwise(yy)) > Q(1, 10)
    print("Eight distinct positive-K boxes, each with both flag determinants nonzero.")
