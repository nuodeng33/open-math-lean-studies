"""SpinGain 87. Lower bound with five exact negative directions."""
from math import comb
from sg_exterior import F, M, ax, mul, parity, scale, wpow
from sg_power import signed_square, witness


def check():
    n = 10**6
    x = F(171897, 10**12)
    offset = 1144
    m2 = F(9, 32)
    odd = [parity(m, 2) for m in M]
    even = [parity(m, 0) for m in M]
    b = wpow(n)
    columns = [scale(n, mul(wpow(n-1), m)) for m in odd]
    cumulant = ax(scale(comb(n, 2), signed_square(odd)), -n//2, signed_square(even))
    z = scale(m2/2, mul(wpow(n-2), cumulant))
    r2 = witness(b, z, columns, m2, 3*n, offset, x)
    assert F(4, 21) < F(436436, 10**6)**2 < r2 < F(436437, 10**6)**2
    print("87 PASS. All zero/two-forms. 0.436436 < lower witness < 0.436437.")


if __name__ == "__main__":
    check()
