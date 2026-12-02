"""Cross-check the two coordinate charts, the repository guards and the cusp terms.

Run with Python 3 in a checkout containing degree32/guarded_B and degree32/algebra.
All coefficients are rational. The second sample lies on the exceptional divisor.
"""
from fractions import Fraction as F
from math import factorial
from pathlib import Path
import sys

degree32 = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(degree32 / "guarded_B"))
import recover as old
from square_inverse import add, sub, scale, mul, divide, vector

SLOTS = (10, 9, 7, 6, 5, 3)


def ser_div(a, b):
    out = []
    for i, ai in enumerate(a):
        out.append((ai - sum(out[j]*b[i-j] for j in range(i))) / b[0])
    return out


def ser_sqrt(a):
    assert a[0] == 1
    out = [F(1)]
    for i in range(1, len(a)):
        out.append((a[i] - sum(out[j]*out[i-j] for j in range(1, i))) / 2)
    return out


def reversed_coeffs(p, d, n=17):
    return [F(p[d-i]) if 0 <= d-i < len(p) else F(0) for i in range(n+1)]


def inspect(t3):
    c = list(map(F, [-2, 1, 2, 3, -1, -1, 2, 0, 1]))
    quartic = list(map(F, [0, 1, -2, 0, 1]))
    m = add(mul(c, add(quartic, [2])), [1, 2, -2, t3, 3, -1, 2])
    q = F(2)
    diff = add(add(scale(q, c), scale(F(-3, 2), quartic)), [3, 2, -1])
    b = add(m, diff)
    f = add(add(mul(c, mul(b, sub(m, diff))), mul([1,-1,2,0,3], b)),
            add(scale(2, c), [-1,2,2,0,-2]))

    def digits(b):
        a, e = divide(f, b)
        v, j = divide(a, b)
        return v, j, e

    v, j, e = digits(b)
    m4, lc = divide(b, v)
    h4, rm = divide(v, m4)
    rho, alpha = rm[3], j[11]/rm[3]
    de = alpha*rho - divide(lc, h4)[1][3]
    rc = reversed_coeffs(c, 8)
    sw = ser_sqrt(ser_div(reversed_coeffs(f, 32), rc))
    rad = ser_div(sw, rc)
    t6, t5, t3r = rad[6], rad[7], rad[9]+c[6]*rad[7]+c[5]*rad[6]
    sig = -(rad[9]+quartic[1]*rad[6]+quartic[2]*rad[7])/2
    h = c[3] - c[6]*quartic[1] - c[5]*quartic[2]+2*quartic[2]*quartic[1]

    source_free = [c[i] for i in (6,5,4,2,1)] + [b[8], b[4]]
    cc, dd = old.upper(f, *source_free)
    red, piv = old.reduction(f, cc, dd)
    tabs = old.divide_pivots(dd, old.bases(cc, dd)[1])[0]
    guards = (piv[-1], tabs[3]+(dd[10]-2*cc[6])*tabs[5]
              +(dd[9]-2*cc[5])*tabs[6], old.prefix_guard(cc, dd))
    assert (tabs[6],tabs[5],tabs[3]) == (t6,t5,t3r)
    assert guards == (alpha, -de, rho) == (-2*q, -2*sig, h)
    assert all(b[i] == sw[12-i]+q*(c[i] if i <= 8 else 0)
               for i in (10,9,8,6,5))
    if sig:
        reconstructed = old.recover(f, source_free)
        assert reconstructed.c == c and reconstructed.d == b
        assert not any(reconstructed.residuals)

    # Shift the actual b and freeze its high slots. The constant shift enforces
    # the x^11 condition. For the low projection the span W is fixed.
    n = [0, t5/(2*q), t6/(2*q)]
    kappa = 2*n[1]*n[2]/j[11]
    w = [old.monomial(i) for i in (0,1,2,4)] + [v]

    def row(u, t):
        k = add(scale(u, m4), scale(t, n))
        bc = add(b, k)
        _, jj, ee = digits(bc)
        assert jj[11] == j[11]
        shift = ee[11]/jj[11]
        final = add(bc, [shift])
        _, final_j, final_e = digits(final)
        assert not final_e[11] and final_j[11] == j[11]
        residual = old.divide_pivots(final_e, w)[0]
        return shift, [residual[i] for i in SLOTS]

    assert row(0,2)[0]-2*row(0,1)[0]+row(0,0)[0] == 2*kappa
    cubic = old.divide_pivots(mul(m4, m4), w)[0]
    # At x^9 the only weight-6 terms (wt(u)=3, wt(t)=2) are
    # -t5*u^2 and 2*kappa*n1*t^3. At (6,5,3) the unique weight-9
    # term is -u^3 times the reduced m4^2.
    for a, d in [(F(1), F(1)), (F(-2),F(3,2))]:
        rows = [row(a*i**3,d*i**2)[1] for i in range(12)]
        def coef_top(col, n):
            values = [r[col] for r in rows]
            for _ in range(n):
                values = [y-x for x,y in zip(values,values[1:])]
            assert len(set(values)) == 1
            return values[0] / factorial(n)
        assert coef_top(1,6) == -t5*a*a + 2*kappa*n[1]*d**3
        assert all(coef_top(j,9) == -a**3*cubic[SLOTS[j]] for j in (3,4,5))
    print(f"alpha={alpha}, rho={rho}, Delta={de}, 2sigma={2*sig}, "
          f"t6={t6}, t5={t5}, kappa={kappa}, "
          f"low cubic={tuple(-cubic[i] for i in (6,5,3))}")


if __name__ == "__main__":
    inspect(1)
    inspect(-8)
