"""Exact weighted checks at the two exceptional B axes."""

import sympy as sp
from b_axes import U0, U1, U2, C, J, P, Q, S, de, ds, dt, f, g, h, uv
from b_growth import B, chi, d, e, head, k, names, r, s, sub, t, u, v, w, zero
from b_growth import l as ell


def warp(f0):
    return sub(f0, B=ell + B)


wt = [1, 2, 0, 2, 2, 1, 4, 0, 0, -1]


def lead(f0, wt=wt):
    n = max(sum(i * j for i, j in zip(mon, wt)) for mon in f0.to_dict())
    return n, head(f0, wt, n)


d0 = warp(sub(U0, s=s + uv(ds), e=e + uv(de)) + h**3 * uv(g).derivative(0))
d2 = warp(sub(U2, s=s + uv(ds), e=e + uv(de)) + h**3 * uv(g).derivative(2))

Sw = warp(uv(f.derivative(6).derivative(3)))
sw0 = sub(Sw, r=r + warp(S) / 2)
dd0 = sub(d0, r=r + warp(S) / 2)

assert dd0 % sw0 == zero
uu = dd0 // sw0
assert lead(uu)[0] <= 1
assert (d0 - uu * Sw) % warp(S) == zero
assert d2 % warp(S) == zero
hh = (d0 - uu * Sw) // warp(S)
assert lead(hh) == (3, -15 * u * v * ell * sub(h, B=ell) ** 2)
assert lead(d2 // warp(S))[0] <= 2
print("two exact tangential identities and leading orders OK")


def trans(obj):
    return warp(uv(obj))


H0 = sub(h, B=ell)
G0, P0, Q0, C0, J0 = [trans(x0) for x0 in (g, P, Q, C, J)]
caps = iter(
    [
        [[5, 2], [6, 2]],
        [[4, 1]],
        [[3, 0], [4, 0]],
        [[4, 2]],
        [[6, 3, 0], [6, 4, 0]],
        [[5, 2]],
        [[4, 1], [4, 2]],
        [[5, 2, 0]],
        [[7, 4, 2]],
        [[6, 3]],
        [[5, 2, 0]],
        [[3, 0], [4, 0]],
        [[2]],
        [[1]],
        [[0]],
        [[2]],
        [[9, 6, 4, 2], [10, 7, 4, 2]],
        [[8, 5, 3, 0], [8, 6, 3, 0]],
        [[7, 4, 2, 0], [8, 5, 2, 0]],
        [[8, 6, 3, 0]],
    ]
)
for label, obj in zip("GPQCJ", (G0, P0, Q0, C0, J0)):
    for j in [-1, 0, 1, 2]:
        pol1 = obj.derivative(j) if j >= 0 else obj

        def bounds(weightb, pol1=pol1):
            return [
                max(
                    [
                        sum(i * j for i, j in zip(mon, wt[:3])) + weightb * mon[9]
                        for mon in pol1.to_dict()
                        if mon[3] == tw
                    ]
                    + [-99]
                )
                for tw in range(4)
            ]

        row = next(caps)
        for weight, want in zip([-1, 0], [row[0], row[-1]]):
            assert bounds(weight) == want + [-99] * (4 - len(want)), (label, j, weight)
print("twenty coefficient and derivative bounds at both weights OK")
assert lead(Q0.derivative(3), wt[:3] + [4] + wt[4:])[1] == -6 * v * w
assert lead(Q0.derivative(0), [2, 4, 0, 5])[1] == -5 * v**3
assert lead(J0.derivative(3), wt[:3] + [4] + wt[4:])[1] == -3 * ell * v * w**2
assert lead(G0)[1] == 5 * u**3 * v * ell + 3 * H0 * u * v * v + B * v**3
assert lead(J0.derivative(0))[1] == 55 * u**2 * v**3 * ell + 11 * H0 * v**4 // 2
assert lead(trans(ds))[1] == 3 * u * v
assert lead(trans(de))[1] == -3 * u * u * ell // 2
assert lead(trans(dt))[1] == 3 * v * v // 2
f1 = trans(f)
wt1 = [1, 2, 0, 2, 3, 2, 4, 0, 0, -1]
assert lead(warp(U0), wt1)[1] == H0**3 * (-15 * u * u * v * ell - 3 * v * v * H0)
assert lead(warp(U1), wt1)[1] == H0**3 * (
    -5 * u**3 * ell - 6 * u * v * H0 - 3 * v * v * B
)

names1 = {i: sp.symbols(i) for i in names}
sx, ex, tx = sp.symbols("s e t")
h1 = sp.symbols("h")
vals = {"u": 1, "v": 1, "l": 1, "A": 0, "k": 0, "chi": -5, "B": sp.Rational(25, 3)}
F = []
for j in (0, 1, 4, 5, 6):
    pol = lead(f1.derivative(j), wt1)[1]
    pp = sp.sympify(str(pol).replace("^", "**"), locals=names1)
    ps = sp.expand(
        pp.subs({"chi": h1 + names1["A"] * names1["l"] - names1["k"] * names1["l"]})
    )
    assert not (ps.has(names1["A"]) or ps.has(names1["k"]))
    pp = sp.expand(pp.subs(vals))
    ux, vx, lx = sp.symbols("u v l")
    ren = ps.subs(
        {
            h1: -5 * lx * ux**2 / vx,
            "B": 25 * lx * ux**3 / (3 * vx**2),
            sx: sx * ux * vx,
            ex: ex * lx * ux**2,
            tx: tx * vx**2,
        },
        simultaneous=True,
    )
    factor = sp.cancel(ren / pp)
    assert set(factor.free_symbols) <= {ux, vx, lx}
    assert len(sp.Poly(sp.fraction(factor)[0], ux, vx, lx).terms()) == 1
    assert len(sp.Poly(sp.fraction(factor)[1], ux, vx, lx).terms()) == 1
    assert factor != 0
    F.append(pp)
assert list(sp.groebner(F, sx, ex, tx)) == [1]
print("B=ell ordinary x-axis unit ideal OK")

wt2 = [2, 3, 1, 5, 7, 4, 7, 0, 0, 0, 0, -3]
wt_m = [0, 0, 0, 1, 2, 0, 2]
f2 = uv(f)
for j0 in range(7):
    pol = f2.derivative(j0)
    ml0, pl0 = lead(pol, wt2)
    mm0, _ = lead(pol, wt_m)
    assert ml0 == [16, 15, 17, 13, 11, 14, 11][j0]
    assert mm0 == [4, 4, 4, 3, 4, 4, 2][j0]
    if j0 == 4:
        assert lead(pol + s**2 * ell - 6 * u * v * s * ell, wt2[:-1])[0] <= 11

assert lead(f2.derivative(1), wt2)[1] == 6 * v * w * s * B - 3 * d * s**2 + w**3 * B
assert (
    lead(f2.derivative(0), wt2)[1]
    == 12 * u**2 * w * s * B + 3 * u * s**2 * chi - 6 * u * s * t * B - 6 * w * s * e
)
assert lead(f2.derivative(5), wt2)[1] == -6 * u * w * s - s**2 * k + 2 * s * t
assert lead(f2.derivative(6), wt2)[1] == -3 * u**2 * s * B + 2 * s * e
print("ell=0 large S leading forms OK")
