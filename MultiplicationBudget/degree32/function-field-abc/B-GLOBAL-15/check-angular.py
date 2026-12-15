"""A regular B inverse in every weighted (Y5,Y3) direction.
Python 3, python-flint 0.9.0.  Uses rational box bounds only.
"""

from flint import fmpq as Q
from flint import fmpq_mpoly_ctx as mc

if not __debug__:
    raise RuntimeError("Enable assertions")
C = mc.get(["w", "d"])
w, d = C.gens()

# In the A=1 shape use the series variable w*t to clear denominators.
r = w + 5 * d / 2 - Q(35, 24)
cw = (
    5 * w * w / 4
    + 5 * (-77 + 72 * d + 48 * d**2) * w / 192
    + (480 * d**3 - 480 * d**2 - 126 * d + 157) / 288
)
D = [1, w, w * w * d, w**3 * r, w**3 * cw]


def powlist(t):
    a = [Q(1)]
    for k in range(1, 14):
        a.append(
            sum(((1 + t) * i - k) * D[i] * a[k - i] for i in range(1, min(4, k) + 1))
            / k
        )
    return a


def strip(a, k):
    assert not a % w**k
    return a // w**k


fi, gi, hi = [powlist(t) for t in [Q(-1, 2), Q(1, 2), Q(-3, 2)]]
assert not fi[7]
g = strip(gi[11], 10)
x = strip(2 * fi[8], 6)
y = strip(2 * (fi[9] + w * fi[8]), 7)
f = strip(-2 * gi[13] + 3 * w * gi[12] + w * w * (3 * d - Q(15, 4)) * gi[11], 10)
j = strip(
    (hi[5] + 5 * w * hi[4] / 2) * (hi[5] - 3 * w * hi[4] / 2)
    - hi[3] * (hi[7] + w * hi[6] - 15 * w * w * hi[5] / 4),
    8,
)
fw = f.derivative("w")
fd = f.derivative("d")


def deriv(a):
    return a.derivative("d") * fw - a.derivative("w") * fd


z = (
    deriv(g) * x * w * y
    + 29 * deriv(x) * g * w * y
    - 5 * deriv(w) * g * x * y
    - 27 * deriv(y) * g * w * x
)

lo = Q(86873, 100000)
i1 = Q(86883, 100000)
i2 = Q(86884, 100000)
hi = Q(86893, 100000)
wlo = Q(5, 10000)
whi = Q(21, 10000)


def test(poly):
    a = poly.to_dict()
    m = a.pop((0, 0), 0)
    r = sum(abs(v) for v in a.values())
    if m > r:
        return 1
    if m < -r:
        return -1
    return 0


def box(a, b, c, e):
    return ((a + b) / 2 + (b - a) * w / 2, (c + e) / 2 + (e - c) * d / 2)


def line(poly, a, b, c, e, n=0):
    if test(poly.compose(*box(a, b, c, e))) == 1:
        return 1
    assert n < 18
    m = (a + b) / 2
    t = (c + e) / 2
    return line(poly, a, m, c, t, n + 1) + line(poly, m, b, t, e, n + 1)


def check(a, b, c, e, guard, n=0):
    args = box(a, b, c, e)

    def sg(h):
        return test(h.compose(*args))

    if sg(f):
        return [n, 1, 0]
    if sg(fw) == -1 and sg(g) == 1 and sg(j) == 1 and sg(z) == -1 and sg(guard) == 1:
        return [n, 0, 1]
    assert n < 16
    m = (a + b) / 2
    t = (c + e) / 2
    u = [
        check(a1, b1, c1, e1, guard, n + 1)
        for a1, b1 in [(a, m), (m, b)]
        for c1, e1 in [(c, t), (t, e)]
    ]
    return [max(p[0] for p in u), sum(p[1] for p in u), sum(p[2] for p in u)]


print("w-edge sign leaves:", line(f, wlo, wlo, lo, hi), line(-f, whi, whi, lo, hi))
for a, b, guard in [(lo, i1, y), (i1, i2, x), (i2, hi, -y)]:
    print(
        "d interval", a, b, "[depth, excluded, guarded]", check(wlo, whi, a, b, guard)
    )
for t in [lo, hi]:
    a, b = wlo, whi
    for _ in range(20):
        c = (a + b) / 2
        s = test(f.compose(C.constant(c), C.constant(t)))
        assert s
        if s > 0:
            a = c
        else:
            b = c
    assert test(x.compose(*box(a, b, t, t))) == -1
    print("x < 0 at d =", t, "w in", a, b)
print("B angular arc OK")

# Independent axis lower bounds. Centers scaled by 10^22.  Each box uses
# radius 10^(-18). No assertion that these exhaust the real fiber.
xc = [
    (-1418683572133001261782644, 12431226503510562834136396),
    (-1204441732532295290498, -55282051994356109629105),
    (-512588787737815240321, 12223438057069266173132),
    (1606336985604026563835, -3265788456307311753214),
    (3983358065138011164851, 5352935022129306815026),
    (4355776141126363908999, 4680369238463585874571),
    (5650673122537371138213, 2184671220585635423966),
    (6598182648258311066760, 1144411987192915084348),
    (8687387612340789573882, 18818543302268709694),
    (8689196331334873236470, 16358484189068474544),
    (9647991585106283041852, -5428503572791485854774),
    (22399540425838471558386, -29975600459867773698725),
]
yc = [
    (-13684097225582376716644, 88621937913494058637795),
    (91359644377911687994, -3528946221513447967240),
    (1018742912847766541041, 9597691911822580210941),
    (1590913264034044073336, 9424786937641793972318),
    (4388152760903438827006, 4632173057678591468100),
    (5339132784287947731388, 3570263923139035936508),
    (5622116980056516028015, 2224361632532713598139),
    (6218834611799126702748, 6289450680030052657552),
    (8688341075483864677563, 5854203354230311997),
    (9742022093080433107074, -5436379751620518417613),
    (18788138852423440396085, -26635200203511680615095),
]
C0 = [
    (-2654075207044206894402, 31320206586916839765377),
    (643038972917191771675, -4007998673545438813468),
    (894992451354680780113, 10095288420967382442283),
    (4191503357213804262158, 4982868387438628376217),
    (4972590807971241602607, 4146852150610912091109),
    (5442152339454309870441, 2576173939708249504356),
    (8688364037130295997747, 11656689137420002662),
    (12475359197680410396693, -10956735664777937522401),
]


def verify_axis(p, q, guards, centers):
    mag = lambda v: sum(abs(x) for x in v.coeffs())
    cn = lambda v, i, k: v.to_dict().get((i, k), Q(0))
    for i, (dv, wv) in enumerate(centers):
        if i:
            assert dv - centers[i - 1][0] > 2 * 10**4
        radius = Q(1, 10**18)
        uv = (Q(wv, 10**22) + radius * w, Q(dv, 10**22) + radius * d)
        a = p.compose(*uv)
        b = q.compose(*uv)
        aw, ad = cn(a, 1, 0), cn(a, 0, 1)
        bw, bd = cn(b, 1, 0), cn(b, 0, 1)
        det = aw * bd - ad * bw
        assert det
        for t in [w - (a * bd - b * ad) / det, d - (aw * b - bw * a) / det]:
            assert mag(t) < 1
            assert mag(t.derivative("w")) + mag(t.derivative("d")) < 1
        signs = [test(t.compose(*uv)) for t in guards]
        assert all(signs)
        yield signs


assert len(list(verify_axis(f, x, [w, g, j, y], xc))) == 12
assert len(list(verify_axis(f, y, [w, g, j, x], yc))) == 11
poles = [-sg * sf for sw, sg, sf, sj in verify_axis(x, y, [w, g, f, j], C0)]
assert poles.count(-1) == 2 and poles.count(1) == 6
print("Simple real B witnesses: >= 12 on cubic axis, >= 11 on quintic axis")
print(
    "Two signs of n for each sixth-axis shape. Multiplicities >= 4 negative, >= 12 positive."
)


# Positive sixth-coefficient hemisphere
def wedge(a, b):
    return a.derivative("d") * b.derivative("w") - a.derivative("w") * b.derivative("d")


# 26*dlog s = - dlog F = -df/f+3dw/w. dlog(X*sqrt(2G)) = dx/x + dg/(2g) -5dw/(2w)
# normalized derivatives 26 dx/x +13 dg/g +(81-65)dw/w -27 df/f
# and 26 dy/y +13 dg/g +(87-65)dw/w -29 df/f
def orient():
    u = [26, 0, 13, 16, -27]
    v = [0, 26, 13, 22, -29]
    P = [x, y, g, w, f]
    h = C.constant(0)
    for i in range(5):
        for k in range(i):
            m = (u[i] * v[k] - u[k] * v[i]) * wedge(P[i], P[k])
            for t in range(5):
                if t != i and t != k:
                    m *= P[t]
            h += m
    return h


Z2 = orient()


def cert2(a, b, c, e, n=0):
    args = box(a, b, c, e)

    def sg(h):
        return test(h.compose(*args))

    if sg(f) == 1 or sg(x) == -1:
        return [n, 1, 0]
    if sg(g) == 1 and sg(j) == 1 and sg(Z2) == 1:
        return [n, 0, 1]
    assert n < 12, (a, b, c, e, sg(g), sg(j), sg(Z2))
    m = (a + b) / 2
    t = (c + e) / 2
    u = [
        cert2(a1, b1, c1, e1, n + 1)
        for a1, b1 in [(a, m), (m, b)]
        for c1, e1 in [(c, t), (t, e)]
    ]
    return [max(p[0] for p in u), sum(p[1] for p in u), sum(p[2] for p in u)]


print("positive Y6 cap [depth, excluded, guarded]", cert2(wlo, whi, lo, hi))


def edge(a, b, c, e, n=0):
    uv = box(a, b, c, e)
    if test(f.compose(*uv)) == 1 or test(x.compose(*uv)) == -1:
        return 1
    assert n < 10, (a, b, c, e)
    m = (a + b) / 2
    t = (c + e) / 2
    return edge(a, m, c, t, n + 1) + edge(m, b, t, e, n + 1)


print(
    "edges",
    edge(wlo, whi, lo, lo),
    edge(wlo, whi, hi, hi),
    edge(whi, whi, lo, hi),
    edge(wlo, wlo, lo, hi),
)
