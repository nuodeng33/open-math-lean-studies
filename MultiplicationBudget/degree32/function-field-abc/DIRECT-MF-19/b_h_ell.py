"""Exact coefficient bounds at ell=h=0."""

from b_growth import B, ctx, u, v
from b_growth import l as ell
from b_hzero import Ca, Ga, Ja, Pa, Qa, q, top


def coeff(obj, i, r):
    return ctx.from_dict(
        {m[:i] + (0,) + m[i + 1 :]: c for m, c in obj.to_dict().items() if m[i] == r}
    )


G, PP, QQ, CC, JJ = Ga, Pa, Qa, Ca, Ja
pw = PP.derivative(3)

assert pw.derivative(3) == 2 * CC.derivative(1)
ww = [2, 3, 1]
for label, obj, expected in [
    ("P_w", pw, [6, 1]),
    ("P_X", PP.derivative(1), [7, 3]),
    ("J_X", JJ.derivative(1), [12, 8, 4, 0]),
    ("J_w", JJ.derivative(3), [11, 7, 3]),
    ("G_X", G.derivative(1), [6, 1]),
    ("Q_X", QQ.derivative(1), [8, 4, 0]),
    ("Q_w", QQ.derivative(3), [7, 3]),
    ("G", G, [9, 4]),
]:
    assert obj.degrees()[3] == len(expected) - 1
    vls = [top(coeff(obj, 3, k0), ww)[0] for k0 in range(len(expected))]
    assert vls == expected
assert top(coeff(pw, 3, 0), ww)[1] == -5 * q * u**3 + 3 * (B - ell) * v * v
assert top(coeff(PP.derivative(1), 3, 1), ww)[1] == 6 * v * (B - ell)
assert coeff(JJ.derivative(1), 3, 3) == q
assert top(coeff(JJ.derivative(3), 3, 2), ww)[1] == 3 * q * v

print("ell=h=0 transverse support bounds PASS")
