"""Seven real products for degree 42. Python standard library only.

All verification uses integer interval endpoints with denominator 2**160.
The floating-point calculation proposes a preconditioner. No inequality
depends on the accuracy of that proposal.
"""

if not __debug__:
    raise RuntimeError("enable assertions")

# Coordinates in the chart of SEVEN-42.md, multiplied by 2**120.
SEED = (
    1040660123395080387643898912219927349,
    0,
    0,
    96441470101372680276271985097128268,
    7130001755816601599201326225067044,
    -94170334684962649603803936503442092,
    -87094053058366438656625313210620881,
    -350995025308485965589897938366079497,
    664613997892457936451903530140172288,
    -133213493750403724065752103514021544,
    -272889245988835693220779255702181439,
    89159902254490159188368559551389146,
    508992060454244043249957743910247034,
    331146846334053072797788420332336163,
    46112493529004158391271891882561796,
    471793745074357657377792680846059506,
    -383062176356603012699065791227175692,
    89174045443943550970577585122654132,
    -70390350583182277731950593314525439,
    193721876954701116558878538754820749,
    754976645251286695771773133956035998,
    314989475934064489610807125021142774,
    -530977805198985983554262697750626048,
    -826592180144654325417419748176000568,
    156794805974188423896899559151590332,
    115681977894040159526192164439316089,
    3591377618715777007241010263340613632,
    117975584058852632385764908843716912,
    -180042676407199682869485365419775687,
    96401987932498762602245850341389675,
    246106935807205456910595569616426047,
    428064326263799652528167432863875592,
    199857418281945495377117047344816548,
    31779708266852317114618316795603161,
    387496418029404951967480526703811130,
    -263146727611774132234639334664366216,
    -752266286342110160092645058947343875,
    1792495025383669530527096910126224300,
    -1275689074221713723907309055785067290,
    -2820606890534163269487932061492407,
    -30087699501327422242656993481497868,
    75072422507750697914696219586195952,
    -62890523885736193558398504336587028,
    122573145983552856096495775217454778,
    -29432163945975265772093359387034148,
)
FREE = [j for j in range(45) if j not in (8, 26)]
S = 1 << 160
ZERO = (0, 0)
ONE = (S, S)


def add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def neg(a):
    return (-a[1], -a[0])


def mul(a, b):
    if a == ZERO or b == ZERO:
        return ZERO
    v = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(v) // S, -((-max(v)) // S))


def size(a):
    return max(abs(u) for u in a)


def jet(theta, index):
    # Value and derivative with respect to a single active coordinate.
    z, one = (ZERO, ZERO), (ONE, ZERO)

    def plus(a, b):
        return (add(a[0], b[0]), add(a[1], b[1]))

    def minus(a):
        return (neg(a[0]), neg(a[1]))

    def times(a, b):
        if a == z or b == z:
            return z
        return (mul(a[0], b[0]), add(mul(a[0], b[1]), mul(a[1], b[0])))

    def arg(i):
        return (theta[i], ONE if i == index else ZERO)

    def monomial(n):
        return [z] * n + [one]

    def shift(p, a, q):
        out = p.copy() + [z] * max(0, len(q) - len(p))
        for i, b in enumerate(q):
            out[i] = plus(out[i], times(a, b))
        return out

    def lin(p, i, basis):
        for j, q in enumerate(basis):
            p = shift(p, arg(i + j), q)
        return p

    def prod(p, q):
        out = [z] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            for j, b in enumerate(q):
                out[i + j] = plus(out[i + j], times(a, b))
        return out

    def pair(p, q):
        return prod(shift(p, one, q), shift(p, minus(one), q))

    C = lin(monomial(4), 0, [monomial(3)])
    T = lin(monomial(6), 1, [monomial(5), monomial(3)])
    H = [monomial(0), monomial(1), monomial(2), C, T]
    D = pair(lin(T, 3, H[1:4]), lin([], 6, H[1:4]))
    for b in reversed(H):
        D = shift(D, minus(D[len(b) - 1]), b)
    W = H + [D]
    P, Q = [pair(lin(D, i, H[1:]), lin([], i + 4, H[1:])) for i in (9, 17)]
    # In Q-P all powers above 18 vanish identically since the common
    # term D**2 cancels, and each perturbation of D has degree at most 6.
    Z = shift(Q, minus(one), P)[:19]
    F = lin(shift(P, arg(25), Z), 27, W)
    G = lin(shift([], arg(26), Z), 33, W)
    y = lin(prod(F, G), 39, W)
    assert len(y) == 43
    return y


def proposal(jac):
    n = len(jac)
    A = [
        [(jac[j][i][0] + jac[j][i][1]) / (2 * S) for j in range(n)]
        + [float(i == j) for j in range(n)]
        for i in range(n)
    ]
    for i in range(n):
        k = max(range(i, n), key=lambda u: abs(A[u][i]))
        A[i], A[k] = A[k], A[i]
        A[i] = [v / A[i][i] for v in A[i]]
        for j in range(n):
            if i != j:
                A[j] = [a - A[j][i] * b for a, b in zip(A[j], A[i])]
    return [[(round(v * S),) * 2 for v in row[n:]] for row in A]


def dot(a, b):
    y = ZERO
    for u, v in zip(a, b):
        y = add(y, mul(u, v))
    return y


def verify():
    assert len(SEED) == 45 and len(FREE) == 43
    radius = S >> 60
    center = [(v << 40,) * 2 for v in SEED]
    box = [
        (a - radius, b + radius) if j in FREE else (a, b)
        for j, (a, b) in enumerate(center)
    ]
    jac = [[d for y, d in jet(box, j)] for j in FREE]  # columns
    R = proposal(jac)
    f = [y for y, d in jet(center, None)]
    f[-1] = add(f[-1], neg(ONE))
    residual = max(size(dot(row, f)) for row in R)
    norm = max(
        sum(
            size(add(ONE if i == j else ZERO, neg(dot(row, col))))
            for j, col in enumerate(jac)
        )
        for i, row in enumerate(R)
    )
    assert norm < S >> 10
    assert residual < radius >> 10
    print("PASS: ||I-RJ||_infinity < 2^-10, ||R(F(center)-X^42)||_infinity < 2^-70")
    print("verified numerators over 2^160:", norm, residual)


if __name__ == "__main__":
    verify()
