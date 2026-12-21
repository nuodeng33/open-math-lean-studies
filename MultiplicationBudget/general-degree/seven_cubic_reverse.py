"""Independent real certificates for the seven- and eight-product cubic targets.

Run with Python and python-flint, assertions enabled.
Values are real interval polynomials. A single reverse sweep computes
all derivative polynomials, including both dependencies on sqrt(k).
The only input is a vector of integers divided by 10^17.
"""

from flint import arb, arb_mat, arb_poly, ctx

SEED7 = (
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
)
SEED8 = (
    -51666088633817984,
    -165865422497254464,
    41332870907054392,
    132692337997803584,
    -74363178300068960,
    123402493728414960,
    139014240810099360,
    -200763177051076000,
    30047573394799148,
    322571487334126400,
    -450051890979308864,
    90094549444161728,
    45300345578205800,
    -51349082998073904,
    188371488147190240,
    -45763644943631216,
    -54429952641591440,
    33512826947280644,
    -52781649023120688,
    146661866448902720,
    131324272527767328,
    -96784024613076576,
    381556145029185536,
    26062490544663780,
    -71935408883265128,
    700214957795346432,
    -441100033743424960,
    -102007557209106608,
    -127170574314596912,
    166371426608685600,
    381789597399444224,
    -416830213844152384,
    444923655331582080,
    134849468057663152,
    85009333871435152,
    350307970682374336,
    -736672995552088192,
    479984095948482752,
    126330079913411296,
    139958625900647664,
    161939362728239776,
    113174530953549104,
    160807910065997984,
    -408403715603825920,
    353315532858900416,
    98981433029508784,
    -59752192802043288,
    120306178335153696,
    -128570324369717632,
    -29762526016831152,
    -29496335065900216,
    -192320127528739136,
    -113106304247026176,
    -31060121090193260,
    0,
)


def evaluate(z):
    """Return the target residual and reverse-mode Jacobian enclosure."""
    DIM = len(z)
    assert DIM in (43, 55) and z[23] > 0
    vals, tape = [], []

    def node(value, *incoming):
        vals.append(value)
        tape.append(incoming)
        return len(vals) - 1

    def add(i, j):
        return node(vals[i] + vals[j], (i, 1), (j, 1))

    def sub(i, j):
        return node(vals[i] - vals[j], (i, 1), (j, -1))

    def mul(i, j):
        return node(vals[i] * vals[j], (i, vals[j]), (j, vals[i]))

    def scaled(i, c):
        return node(vals[i] * c, (i, c))

    def combine(first, basis):
        result = mul(first, basis[0])
        for j, old in enumerate(basis[1:], 1):
            result = add(result, mul(first + j, old))
        return result

    for scalar in z:
        node(arb_poly([scalar]))
    t = z[23].sqrt()
    root = node(arb_poly([t]), (23, 1 / (2 * t)))
    inv = node(arb_poly([1 / (4 * t)]), (root, -1 / (4 * t * t)))
    one, X, X2, X3, X4, X5, X6, X8 = [
        node(arb_poly([0] * i + [1])) for i in (0, 1, 2, 3, 4, 5, 6, 8)
    ]
    # First four multiplications realize the prefix. The independent
    # entries of H are valid because X^8+uX^6+vX^5+wX^3 is a real
    # product modulo span(1,X,X²,X⁴), using unequal quadratic slots.
    L = add(X4, combine(0, [X2, X]))
    H = add(X8, combine(2, [X6, X5, X4, X3, X2, X]))
    T = mul(H, L)
    V = [H, X4, X2, X]
    M = add(T, combine(8, V))
    R = add(H, combine(12, V[1:]))
    N = combine(15, V)
    K = combine(19, V)
    # Two genuine products. Do not replace these by expanded squares.
    sum0, dif0 = add(M, N), sub(M, N)
    rsum, rdif = mul(root, add(R, K)), mul(root, sub(R, K))
    left = mul(add(sum0, rsum), add(dif0, rdif))
    right = mul(sub(sum0, rsum), sub(dif0, rdif))
    A = scaled(add(left, right), arb("0.5"))
    B = mul(sub(left, right), inv)
    if DIM == 43:
        old = [T, H, X4, X2, X, one]
        F = add(add(A, mul(24, B)), combine(25, old))
        G = add(B, combine(31, old))
        Y = add(mul(F, G), combine(37, old))
        # The two heads at degree 24 cancel in the difference. Algebraically
        # B=MR-NK has degree 20, so all outputs have degree exactly 44.
        assert vals[B][20].contains(1) and vals[B][19].contains(0)
        assert all(vals[B][i].contains(0) for i in range(21, 25))
        assert vals[Y][44].contains(1) and vals[Y][43].contains(0)
        assert all(vals[Y][i].contains(0) for i in range(45, 49))
    else:
        old = [X, X2, X4, H, T, B, A]
        Z = mul(add(A, combine(24, old[:6])), add(B, combine(30, old[:5])))
        Y = add(
            mul(add(Z, combine(35, old)), add(T, combine(42, old[:4]))),
            combine(46, old + [Z, one]),
        )
        # The two heads at degree 24 cancel in the difference. Algebraically
        # B=MR-NK has degree 20, so all outputs have degree exactly 56.
        assert vals[B][20].contains(1) and vals[B][19].contains(0)
        assert all(vals[B][i].contains(0) for i in range(21, 25))
        assert vals[Y][56].contains(1) and vals[Y][55].contains(0)
        assert all(vals[Y][i].contains(0) for i in range(57, 61))

    adj = [arb_poly() for _ in tape]
    adj[Y] = arb_poly([1])
    for i in range(Y, -1, -1):
        for parent, weight in tape[i]:
            adj[parent] = adj[parent] + adj[i] * weight
    residual = arb_mat([[vals[Y][j] - int(j == 3)] for j in range(DIM)])
    jac = arb_mat([[adj[i][j] for i in range(DIM)] for j in range(DIM)])
    return residual, jac


def certify(SEED):
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    DIM = len(SEED)
    print("degree", DIM + 1)
    ctx.prec = 256
    center = [arb(x) / 10**17 for x in SEED]
    for _ in range(4):
        residual, jac = evaluate(center)
        delta = jac.inv() * residual
        center = [(x - delta[j, 0]).mid() for j, x in enumerate(center)]
    residual, jac = evaluate(center)
    B = jac.inv()
    error = B * residual
    Id = arb_mat([[int(i == j) for j in range(DIM)] for i in range(DIM)])

    # Check an ordinary box independently, then an anisotropic box.
    # In the latter the norm is max_i |v_i|/width[i]. Rounding each
    # positive row bound upward gives point-valued widths.
    for scaled_box in (False, True):
        if scaled_box:
            widths = [sum(abs(B[i, j]) for j in range(DIM)).upper() for i in range(DIM)]
            radius = arb(2) ** -30
            qmax = arb("0.42" if DIM == 43 else "0.38")
            opmax = arb(1)
            target = arb(2) ** -31
        else:
            widths = [arb(1)] * DIM
            radius = arb(2) ** (-28 if DIM == 43 else -29)
            qmax = arb("0.58" if DIM == 43 else "0.34")
            opmax = arb(620 if DIM == 43 else 330)
            target = arb(2) ** (-39 if DIM == 43 else -38)
        assert all(0 < w < 620 for w in widths)
        box = [c + arb(0, radius * w) for c, w in zip(center, widths)]
        assert box[23] > (3 if DIM == 43 else arb(1) / 8)
        assert not (box[15] ** 2 - box[23] * box[19] ** 2).contains(0)
        _, der = evaluate(box)
        deficit = Id - B * der
        for i in range(DIM):
            q = sum(abs(deficit[i, j]) * widths[j] for j in range(DIM))
            norm = sum(abs(B[i, j]) for j in range(DIM))
            assert q < qmax * widths[i], (i, "q", q)
            assert norm.upper() <= opmax * widths[i], (i, "norm", norm)
            assert abs(error[i, 0]) < arb(2) ** -150 * widths[i]
        # The inequalities also hold for the exact center inverse.
        assert arb(2) ** -150 + opmax * target + qmax * radius < radius
        print("weighted" if scaled_box else "ordinary", "box, k in", box[23])
        print("all", DIM, "rows, q <", float(qmax), "center correction < 2^-150")
        print(
            "radius",
            float(radius),
            "inverse norm <=",
            int(float(opmax)),
            "target radius",
            float(target),
        )
    print("PASS: both real products, reverse Jacobian, regular centered target")


if __name__ == "__main__":
    certify(SEED7)
    certify(SEED8)
