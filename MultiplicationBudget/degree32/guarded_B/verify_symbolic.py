"""Verify affine dependencies identically in a polynomial ring (python-flint 0.9).

No interpolation or parameter specialization is used. All target coefficients
and all seven free coordinates are independent variables.
"""
from flint import fmpq_mpoly_ctx

from recover import FREE, bases, divide_pivots, forward, reduction, upper, vector
from square_inverse import prefix_guard


def verify():
    names = [f"p{i}" for i in range(31)] + list(FREE) + ["b", "e2", "e1", "h", "z"]
    ring = fmpq_mpoly_ctx.get(names)
    g = dict(zip(names, ring.gens()))
    p = [g[f"p{i}"] for i in range(31)] + [0, 1]
    c, d = upper(p, *(g[name] for name in FREE))
    r0, piv = reduction(p, c, d)
    assert all(r0[i] == 0 for i in (30, 29, 27, 26, 25, 23))
    a = piv[-1]
    e, _ = divide_pivots(d, bases(c, d)[1])
    assert all(value == 0 for i, value in enumerate(e) if i not in (6, 5, 3))
    t6, t5, t3 = e[6], e[5], e[3]
    b, e2, e1, h = [g[name] for name in ("b", "e2", "e1", "h")]
    c[0], d[2], d[1] = b, e2, e1
    r, _ = reduction(p, c, d)
    assert r0[18] - r[18] == t6*b + a*e2
    assert r0[17] - r[17] == t5*b + a*e1
    assert r0[15] - r[15] == (t3+d[10]*t5+d[9]*t6)*b + 2*a*(c[5]*e2+c[6]*e1)
    delta = prefix_guard(c, d)
    d[0] = h
    rh, _ = reduction(p, c, d)
    # True before enforcing the three earlier rows.
    assert r[11] - rh[11] == a*delta*h
    assert all(r[i] == rh[i] for i in (30, 29, 27, 26, 25, 23, 19, 18, 17, 15))
    assert all(r0[i] == rh[i] for i in (30, 29, 27, 26, 25, 23, 19))
    # Change c1 by a new independent variable with the upper pivots re-fitted.
    shifted = [g[name] + (g["z"] if name == "c1" else 0) for name in FREE]
    cc, dd = upper(p, *shifted)
    shifted_r, _ = reduction(p, cc, dd)
    shifted_e, _ = divide_pivots(dd, bases(cc, dd)[1])
    assert shifted_e[6] == t6
    assert r0[19] - shifted_r[19] == t6*g["z"]
    # Conversely, every constructed B model recovers its original upper
    # entries. This checks uniqueness of the first six solved rows.
    cc = vector(8, {8: 1, 6:g["c6"], 5:g["c5"], 4:g["c4"], 3:g["p0"],
                    2:g["c2"], 1:g["c1"], 0:b})
    dd = vector(12, {12:1, 10:g["p1"], 9:g["p2"], 8:g["d8"], 6:g["p3"],
                     5:g["p4"], 4:g["d4"], 3:g["p5"], 2:e2, 1:e1, 0:h})
    dd[7] = cc[3]+cc[6]*dd[9]+cc[5]*dd[10]-2*cc[6]*cc[5]
    target = forward(cc, dd, [g[f"p{i}"] for i in range(6, 20)])
    upper_c, upper_d = upper(target, *(g[name] for name in FREE))
    assert upper_c[1:] == cc[1:] and upper_d[3:] == dd[3:]
    print("Polynomial identities verified for 31 target and 7 free coordinates, plus 5 independent shifts.")


if __name__ == "__main__":
    verify()
