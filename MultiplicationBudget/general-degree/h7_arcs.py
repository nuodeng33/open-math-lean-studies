"""Real arcs of the complete first-order H7 join in history 48.

No samples of a target block. The only root tests are for whole rational
arcs of one cubic in the coefficient gamma. Run with assertions enabled.
"""

import sympy as s

if not __debug__:
    raise RuntimeError("assertions required")
y, l, m, v, g, d, z, k = s.symbols("y l m v g d z k")
W = y**4 + y**3 + l * y**2 + m * y + v
C = y**8 + 2 * y**7 + g * y**6 + d * y**5
# Compute [y^14/W]_{>0} by polynomial multiplication at infinity.
w = [1, 1, l, m, v]
Y = {10: s.S(1)}
for j in range(9, 0, -1):
    Y[j] = s.expand(-sum(w[i] * Y[j + i] for i in range(1, min(10 - j, 4) + 1)))
assert s.degree(s.expand(y**14 - W * sum(Y[j] * y**j for j in Y)), y) <= 4
P8 = g - 6 + z
P7 = d - 3 * g + 2 * z
mm = s.solve(Y[7] - P7 - 2 * (Y[8] - P8), m)[0]
vv = s.solve(Y[6] - g * (Y[8] - P8), v)[0]
F = s.factor((Y[5] - d * (Y[8] - P8)).subs(v, vv).subs(m, mm))
G = s.factor((Y[4] - Y[3]).subs(v, vv).subs(m, mm))
E = (z - 6) * d + 2 * g * z
U = s.rem(G, F, l)
assert s.expand(s.expand(U).coeff(l) + E) == 0 and s.degree(U, l) == 1
assert (
    s.expand(
        F
        - (
            d * g
            - d * l
            + d * z
            - 8 * d
            + 2 * g**2
            + 12 * g * l
            + 2 * g * z
            - 9 * g
            + 7 * l**2
            - 28 * l
            - 14
        )
    )
    == 0
)
discF = s.discriminant(F, l)
assert (
    s.expand(
        discF + 28 * E - (88 * g**2 - 52 * d * g + d**2 - 420 * g + 112 * d + 1176)
    )
    == 0
)
R3 = s.rem(C, W, y).expand().coeff(y, 3)
assert s.expand(R3.subs(v, vv).subs(m, mm) - F).coeff(l) == -4 * g - 2 * d
sub = {d: g / k, z: 6 / (1 + 2 * k)}
assert s.cancel(E.subs(sub)) == 0
J = s.cancel(-k * (2 * k + 1) * U.subs(sub))
assert (
    s.expand(
        J
        - (
            (16 * k**2 + 2 * k - 3) * g**3
            + (-160 * k**2 + 16 * k + 6) * g**2
            + (384 * k**2 + 32 * k - 11) * g
            - 256 * k**2
            - 128 * k
        )
    )
    == 0
)
D = s.discriminant(J, g)
p7 = s.cancel(P7.subs(sub)).as_numer_denom()[0]
p8 = s.cancel(P8.subs(sub)).as_numer_denom()[0]
df = s.cancel(discF.subs(sub)).as_numer_denom()[0]
RF = s.resultant(J, df, g)
RP = s.resultant(J, p7, g)
print("cubic", J)
print("D", s.factor(D))
print("RF", s.factor(RF))
print("RP", s.factor(RP))


def checkroots(f, boxes):
    F = s.Poly(f, k).sqf_part()
    assert F.count_roots(-s.oo, s.oo) == len(boxes)
    assert all(F.count_roots(lo, hi) == 1 for lo, hi in boxes)
    print("inside", boxes)


def box(i):
    return s.Rational(i, 100000), s.Rational(i + 1, 100000)


discboxes = [box(i) for i in (-24171, 62113, 63372, 79793)]
poleboxes = [box(i) for i in (-5283, -1412, 63351, 85817)]
checkroots(D, discboxes)
checkroots(RF, [(0, 0), box(9089), box(56330)])
checkroots(RP, [(-s.S.Half, -s.S.Half), (0, 0), *poleboxes])
assert s.degree(s.gcd(D, s.diff(D, k)), k) == 0


# Determine the colliding and pole sheets by inequalities on root boxes.
def signon(y, interval):
    lo, hi = interval
    num, den = s.cancel(y).as_numer_denom()
    assert s.Poly(num * den, k).count_roots(lo, hi) == 0
    return s.sign(y.subs(k, lo))


A = J.coeff(g, 3)
B = J.coeff(g, 2)
inflection = -B / (3 * A)
doubletest = J.subs(g, inflection)
# Negative means the single root is larger, the smaller two coincide.
assert [signon(doubletest, box) for box in discboxes[1:]] == [-1, 1, 1]
pole = s.solve(p7, g)[0]
assert [signon(s.diff(J, g).subs(g, pole), b) for b in poleboxes[2:]] == [1, 1]
assert [signon(pole - inflection, b) for b in poleboxes[2:]] == [1, -1]
assert [signon(P8.subs(sub).subs(g, pole), b) for b in poleboxes[2:]] == [1, -1]
assert (
    s.expand(J.subs(k, s.Rational(5, 8)) - 3 * (g - 4) * (g - 3) * (3 * g - 10) / 2)
    == 0
)
atmain = {k: s.Rational(5, 8), g: 3}
assert P7.subs(sub).subs(atmain) > 0 and df.subs(atmain) > 0
assert D.subs(k, s.Rational(5, 8)) > 0
assert D.subs(k, 1) > 0 and D.subs(k, -1) > 0
assert s.degree(J, k) == 2
Jinf = J.coeff(k, 2)
assert s.expand(Jinf - 16 * (g - 2) * (g**2 - 8 * g + 8)) == 0
assert s.discriminant(Jinf, g) > 0
assert all(
    discF.subs({d: 0, g: b, z: 0}) > 0
    for b in [2, 4 - 2 * s.sqrt(2), 4 + 2 * s.sqrt(2)]
)
assert s.expand(J.subs(k, -s.S.Half) - (-42 * g**2 + 69 * g)) == 0
# On k>k_pole2 the smallest root has P7<0 and no other pole.
assert J.subs(k, 1).subs(g, 2) < 0 and J.subs(k, 1).subs(g, s.Rational(5, 2)) > 0
assert s.Poly(J.subs(k, 1), g).count_roots(-s.oo, 2) == 0
assert P7.subs(sub).subs({k: 1, g: s.Rational(5, 2)}) < 0
print("arc checks passed")


# Effective compatibility for all parameters, hence through both folds.
ts = s.symbols("u0:8")
AA, BB, R = s.symbols("A B R")
Y = {10: s.S(1), 9: -s.S(1)}
for j in range(8, 2, -1):
    Y[j] = s.expand(
        ts[10 - j] - sum(w[i] * Y[j + i] for i in range(1, min(10 - j, 4) + 1))
    )
mm = s.solve(Y[7] - P7 - 2 * (Y[8] - P8), m)[0]
vv = s.solve(Y[6] - AA - g * (Y[8] - P8), v)[0]
F1 = s.expand((Y[5] - d * (Y[8] - P8)).subs(v, vv).subs(m, mm))
G1 = s.expand((Y[4] - Y[3] + R * Y[5] - BB).subs(v, vv).subs(m, mm))
U1 = s.rem(G1, F1, l)
assert F1.coeff(l, 2) == 7 and s.degree(F1, l) == 2
assert s.degree(U1, l) == 1 and s.expand(U1.coeff(l) + E + R * d - 2 * AA) == 0
assert (
    s.expand(R3.subs(v, vv).subs(m, mm) - F1).coeff(l)
    == -2 * d - 4 * g + 4 * ts[2] + ts[3]
)
print("deformed identity passed")
