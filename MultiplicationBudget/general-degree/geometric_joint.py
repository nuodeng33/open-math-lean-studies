"""Outward-rounded proof on the original 47 coefficients, independent of the mark equations."""

from flint import arb, arb_mat, arb_poly, ctx

if not __debug__:
    raise RuntimeError("enable assertions")

ctx.prec = 360
n = 47
band = 128
zero = arb(0)
seeds = [
    [
        "0.2470022728796984",
        "0.75",
        "-0.1852517046597738",
        "0.26655405533871745",
        "-0.32419048315460414",
        "-0.3089630688954657",
        "-0.2714925025354627",
        "0.6351683538012899",
        "-0.33436590808057415",
        "0.2425695301119531",
        "0.15672165777042524",
        "0.049213400896795156",
        "0.1283066391973114",
        "-0.00531959404407302",
        "0.016795384522764634",
        "-0.3467212827587388",
        "0.4676199904954019",
        "0.12658449480494688",
        "0.22199312435338805",
        "0.05277688200848184",
        "0.041888907442528316",
        "-0.020149075796770003",
        "0.022209588386951706",
        "0.013473540111592353",
        "-0.010090464859855729",
        "-0.010788540327295997",
        "0.5910738709196897",
        "-0.3190774124132827",
        "0.22195006844595974",
        "0.15113997993117256",
        "0.04686408843704592",
        "0.13236396376135767",
        "-0.0037938329576094054",
        "0.01602861708995436",
        "0.024606700448397575",
        "-0.0054348034920723275",
        "0.0013372949783691417",
        "0.00026701153415954065",
        "0.006432930303467721",
        "0.0035888349037672385",
        "-0.0020582182708762577",
        "0.22629185091637263",
        "0.19514904771989489",
        "-0.10433942125426038",
        "0.08182316737076999",
        "0.0445431274731192",
        "0.004073354838971144",
    ],
    [
        "0.02249671089623773",
        "0.75",
        "-0.016872533172178298",
        "0.16815713706173888",
        "-0.02952693305131202",
        "-0.3064200629619389",
        "-0.02690588567448905",
        "0.625084350333525",
        "-0.4092906829203694",
        "0.19172072957113007",
        "0.0165179060142482",
        "-0.01409870982444027",
        "0.00037767377431289833",
        "-0.0030784154262151362",
        "-0.0005134249941433021",
        "0.07711840075246962",
        "0.351565930349766",
        "0.0190527059706235",
        "0.0032529901490197396",
        "0.0005993079565841229",
        "0.00036106484462258425",
        "-0.00023865620469897702",
        "0.00010959094858904905",
        "0.00000942514384626148",
        "0.0000013063177543241793",
        "0.0000011064929992346612",
        "0.6446484353215529",
        "-0.407781931973907",
        "0.1985987953113877",
        "0.01689065477310936",
        "0.01748424098740586",
        "0.00009158273509442608",
        "0.004707829063367964",
        "0.0005288275260147403",
        "-0.007049354912220135",
        "0.12725424541692806",
        "0.07691177572840198",
        "-0.05238156885944629",
        "0.023484451144541858",
        "0.0020539949203736262",
        "0.01602328940316143",
        "0.0031855235443396094",
        "-0.12427330493921986",
        "-0.011065865532101267",
        "-0.043834663755786776",
        "-0.0023610421309644036",
        "-0.00038720452994179557",
    ],
]
X = arb_poly([0, 1])
I = X**0


def chart(base):
    def row(j, basis):
        return sum((base[j + i] * q for i, q in enumerate(basis)), arb_poly([]))

    L = X**4 - X**2 + base[0] * X
    H = X**8 + row(1, [X**i for i in (6, 5, 4, 3, 2, 1)])
    T = H * L
    V4 = [T, H, X**4, X**2, X, I]

    def product(i):
        return (T + row(i, V4[1:-1])) ** 2 - row(i + 4, V4[1:-1]) ** 2

    A = product(7)
    S = H + row(15, V4[2:])
    Z = (A + row(19, V4[:-1])) * S + row(24, V4[:2])
    A2 = product(26)
    lam = 2 * (base[26] - base[7])
    J = A2 - A + lam * row(41, V4)
    eq7 = ((A + row(35, V4)) * lam + base[34] * J) * J - lam**2 * X**44
    geom = Z**3 - S * X**88
    return eq7, geom


def system(x):
    # Use a second coefficient block to differentiate once. All ordinary
    # X degrees are at most 96 throughout the straight-line calculation.
    z = [arb_poly([y]) for y in x]

    def extract(y, off=0):
        g, h = y
        return [g[off + 44 - j] for j in range(2, 27)] + [
            h[off + 96 - j] for j in range(2, 27) if j not in (2, 3, 5)
        ]

    val = extract(chart(z))
    assert len(val) == n
    der = []
    for i in range(n):
        z[i] += X**band
        der.append(extract(chart(z), band))
        z[i] = arb_poly([x[i]])
    return arb_mat([[v] for v in val]), arb_mat(der).transpose()


def certify(raw):
    x = [arb(str(q)).mid() for q in raw]
    for _ in range(5):
        v, A = system(x)
        dx = A.solve(v).entries()
        x = [(s - d).mid() for s, d in zip(x, dx)]
    v, A = system(x)
    B = A.inv()
    r = arb(2) ** -120
    xx = [s + arb(0, r) for s in x]
    _, J = system(xx)
    eye = arb_mat([[int(i == j) for i in range(n)] for j in range(n)])
    assert all(sum(abs(a) for a in row) < arb(1) / 8 for row in (eye - B * J).tolist())
    assert all(abs(a) < r / 8 for a in (B * v).entries())
    assert all(sum(abs(a) for a in row) < 2**28 for row in B.tolist())
    assert all(abs(q) < 2 for q in xx)
    lam = 2 * (xx[26] - xx[7])
    assert 0 not in lam and abs(lam) < 1
    assert all(0 not in xx[j] for j in (0, 11, 24))
    assert xx[0] > 0 and xx[3] > 0
    h = xx[4] - xx[1] * xx[0] + xx[2] - 2 * xx[0]
    assert 0 not in h
    assert xx[2] < 0 and ((-xx[2] > arb(1) / 10) if lam < 0 else (-xx[2] < arb(1) / 10))
    f7, g = chart([arb_poly([q]) for q in xx])
    y17 = f7[17] / lam**2
    z17 = g[69] / 2
    print("Uniform bounds: inverse < 2^28, contraction error < 1/8, step < radius/8.")
    print("H_5", xx[2].str(12), "spacing", lam.str(12), "readout on T", xx[24].str(12))
    print(
        "Next row 17: actual",
        y17.str(12),
        "geometric",
        z17.str(12),
        "defect",
        (y17 - z17).str(12),
    )
    assert y17 < 0 and z17 < 0 and 0 not in y17 - z17
    if lam < 0:
        assert arb(7) / 4 < z17 / y17 < 2
    else:
        assert arb(1) / 1500 < z17 / y17 < arb(1) / 1000


for raw in seeds:
    certify(raw)
