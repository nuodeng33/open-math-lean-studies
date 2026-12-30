"""Explicit common rational angles and the all-mask bound in note 95."""
from math import comb
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "SpinGain"))

from sg_exterior import (
    EPS, F, M, VIN, W, WIN, ax, dual_column, fm, mul, parity, scale, sumof, wpow,
)
from sg_power import signed_square, witness


def check():
    p = 65539
    z = F(1, p+1)
    cos = (1-z*z)/(1+z*z)
    y = 2*cos*cos-1
    a = (1+y)*(25+9*y*y-2*y)/(36+24*y*y+4*y**4)
    assert 0 < 1-a < F(1, 10**18)
    t = F(40908252223709519, 10**22)
    assert t.numerator % p == 0 and t.denominator % p != 0
    n, offset = 10**10, 216003
    J = sumof(*(scale(F(e, 128), fm(vi, dual_column(vi))) for e, vi in zip(EPS, VIN)))
    odd = [parity(m, 2) for m in M]
    even = [parity(m, 0) for m in M]
    z0 = sumof(J, scale(2, W))
    b = wpow(n)
    tau = 2*(3+2*a)*n
    columns = [scale(n, mul(wpow(n-1), m)) for m in odd]
    cumulant = ax(scale(comb(n, 2)*(1+a)**2, signed_square(odd)),
                  -n//2*(1-a)**2, signed_square(even))
    z = sumof(scale(n*a, mul(wpow(n-1), z0)),
              scale(F(9, 64), mul(wpow(n-2), cumulant)))
    m2 = F(9, 32)*(1+a)**2
    r2 = witness(b, z, columns, m2, tau, offset, t*t)
    assert F(4590680013, 10**10)**2 < r2 < F(4590680014, 10**10)**2
    print("95 PASS. All zero/two-form masks. 0.4590680013 < lower witness < 0.4590680014.")


if __name__ == "__main__":
    check()
