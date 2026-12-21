"""A raw real inverse through row 16 of sqrt(Z^3/S).
Standard library only. Decimal supplies a proposal; all checks are rational.
"""

from decimal import Decimal, localcontext
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("enable assertions")

SEED = [
    826692179302555234299679404433738679760192970656254361200958950974019432253446173491145062817989,
    1601990276940682561796266279627164085952028391767489577460281205866664794335480412517221565202432,
    -620019134476916425724759553325304009820144727992190770900719213230514574190084630118358797113492,
    447489507686150043692404942488467921683554414612164085656409011410669945605882429753805235537231,
    -1085033485334603745018329218319282017185253273986333849076258623153400504832648102707127894948611,
    -483066204899233986274585805560585616334528243011187825816845991443723936479677147480594996453814,
    -868237879124985411145925080415929553679100482391061784677741647745312357751040169406371136510287,
    -347945306997576920350142216998920453925176281944117676384523053209270788958965230811331123333182,
    623197599343947198821459772696729351061201068403008318830811305946848788908853843748949272099167,
    326204403594133100675242259825882204821435129016205033677216387606802317842835639110138356866915,
    617346872615040529760088914061684446633606746125113354293945348996003856513302480850098249285249,
    1542457503997882355922371119501473066391657902558606099315636736321223762517441089270843491375869,
    -137040962361111412168806224233187602912001730874783099963277588551228824504292717020219243594927,
    -684283683880250454851670246274680887967582722559680422804327211978179375850061638175291921273576,
    487736583487546803207591792975447622472380123516771868849031391099306408683292113910930416518849,
    1234177993032361451989265164325275645623714093895843803930944082412054761955636881133413614885978,
    -599274100486097342560044939911057655196253082670886034446696831407510362781989125955658083868556,
    1582484962567592640650583423525766873496672242662209464805019298545139441337561353650678373307251,
    843771029721622735234072607250105463601046811388525951270750848826371447748515475888381540472819,
    -197499876868559420104456991295713952229668238755803602481532307184327843680770244496019562258025,
    -428396298050564463622911116836584442475793485929965422791506538643279990886131898415059698603437,
    844976210614452307550518957809175747899289257920674522062019642886883760429846763562683301519456,
    838951418612207822529174711106928645868647601451742130319296315393444991241711847973585980933939,
    -534701930148802831214928824817445068662006831404650291976680071612876817811593293844065538061586,
    177477685952672931677833129556249018406441091801743397365014620556152205350825042497219883039648,
    58154200561100372216069680808889795026382997485275958626061264115218471260001943891365479679347,
    -8547621083307072728899161426037881725047771383031633059819000972423907313700912154839989683983,
]
N = 27
assert len(SEED) == N
z = [F(v, 2**320) for v in SEED]


def mono(j):
    return [0] * j + [1]


def add(*terms):
    out = [0] * max(map(len, terms))
    for a in terms:
        for j, w in enumerate(a):
            out[j] += w
    return out


def scale(c, a):
    return [c * v for v in a]


def mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        if u:
            for j, vv in enumerate(b):
                if vv:
                    out[i + j] += u * vv
    return out


def lin(c, polys):
    assert len(c) == len(polys)
    return add(*(scale(u, f) for u, f in zip(c, polys)))


# L has fixed quadratic coefficient -1.
X = mono(1)
X2 = mono(2)
X4 = mono(4)
L = [0, z[0], -1, 0, 1]
H = [0, z[6], z[5], z[4], z[3], z[2], z[1], 0, 1]
T = mul(H, L)
S = add(H, lin(z[7:11], [X4, X2, X, [1]]))
e8 = [H, L, X2, X]
V = add(T, lin(z[11:15], e8))
W = add(T, lin(z[15:19], e8))
P = lin(z[19:24], [T, H, L, X2, X])
Q = lin(z[24:27], [T, H, X4])
B = add(mul(V, W), P)
Z = add(mul(S, B), Q)
Z2 = mul(Z, Z)
F0 = add(mul(Z2, Z), scale(-1, [0] * 88 + S))
assert F0[96] == 0 and F0[95] == 0
f = F0[68:95]


def column(i):
    zero = [0]
    dL = X if i == 0 else zero
    dH = mono([0, 6, 5, 4, 3, 2, 1][i]) if 1 <= i <= 6 else zero
    dT = add(mul(H, dL), mul(dH, L))
    ds = add(dH, [X4, X2, X, [1]][i - 7] if 7 <= i <= 10 else zero)

    def operand(j):
        return add(
            dT,
            scale(z[j], dH),
            scale(z[j + 1], dL),
            e8[i - j] if j <= i < j + 4 else zero,
        )

    dP = add(
        lin(z[19:22], [dT, dH, dL]), [T, H, L, X2, X][i - 19] if 19 <= i <= 23 else zero
    )
    dQ = add(lin(z[24:26], [dT, dH]), [T, H, X4][i - 24] if 24 <= i <= 26 else zero)
    dB = add(mul(operand(11), W), mul(operand(15), V), dP)
    dZ = add(mul(dB, S), mul(B, ds), dQ)
    return add(scale(3, mul(Z2, dZ)), scale(-1, [0] * 88 + ds), [0] * 97)[68:95]


J = list(zip(*(column(i) for i in range(N))))


def inverse_proposal():
    with localcontext() as ctx:
        ctx.prec = 76

        def conv(x):
            return Decimal(x.numerator) / Decimal(x.denominator)

        M = [
            [conv(x) for x in r] + [Decimal(i == j) for j in range(N)]
            for i, r in enumerate(J)
        ]
        for i in range(N):
            p = max(range(i, N), key=lambda k: abs(M[k][i]))
            M[i], M[p] = M[p], M[i]
            M[i] = [x / M[i][i] for x in M[i]]
            for k in range(N):
                if i != k:
                    M[k] = [x - M[k][i] * y for x, y in zip(M[k], M[i])]
        return [[F(round(x * (2**128)), 2**128) for x in r[N:]] for r in M]


D = inverse_proposal()


def dot(u, v):
    return sum(x * y for x, y in zip(u, v))


err = max(
    sum(abs((i == j) - dot(r, c)) for j, c in enumerate(zip(*J)))
    for i, r in enumerate(D)
)
res = max(abs(dot(r, f)) for r in D)
norm = max(sum(map(abs, r)) for r in D)
rad = F(1, 2**140)
assert max(map(abs, z)) + rad < 1
# Coefficient l1 bound, counting both the variable and parameter monomials.
l, h = 3, 7
t = l * h
a = t + h + l + 2
b = a * a + t + h + l + 2
c = (h + 4) * b + t + h + 1
bound = 15 * 14 * (c**3 + h + 4)
print("Hessian majorant", bound)
print("defect, residual, norm", float(err), float(res), float(norm))
assert norm < 2**40 and bound < 2**52
assert err < F(1, 4) and res < rad / 4
assert norm * bound * rad < F(1, 4)
# Head guards. Each guard expression uses low degree on the unit box.
e, u, v, _, w = z[:5]
hh = w - u * e + v - 2 * e
r = z[7]
aa = (u + 1) * r - z[8]
bb = (v - e) * r - z[9]
chi = r * hh - aa * (v - 2 * e) - bb * (u + 2)
guards = [e, hh, aa, bb, chi, z[11] - z[15], z[24]]
print("guards", [float(y) for y in guards])
assert min(map(abs, guards)) > F(1, 64)
assert 256 * rad < F(1, 128)
assert F(-12, 1000) < F0[67] / 2 - bound * rad < F0[67] / 2 + bound * rad < F(-11, 1000)
print("Geometric coefficient 15 at center", float(F0[67] / 2))
print("PASS")
