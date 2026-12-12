"""Uniform step away from zero diversity, at length four and width one."""
from fractions import Fraction as Q
from verify_o8_effective_step import certificate
from verify_o8_length_four import multiple


def sufficient(d):
    d = Q(d)
    if not 0 < d <= 1:
        raise ValueError("require a lower endpoint 0 < d <= 1")
    B = 9
    p = certificate(4, d)
    cap = Q(1, 512*B**3)
    eta = min(Q(1, 2**p), d/(1024*B*B), cap)
    assert 4*eta*B < d/(64*B)
    assert 2*eta*B < d/68 and 3*(eta*B)**2 < d/68
    return eta


def check():
    B = 9
    cap = Q(1, 512*B**3)
    err = Q(1, 10**8)
    assert (cap*B)**2 < err
    assert (cap*B)**2/4 < Q(1, 512*16)
    assert 4*cap*B < Q("0.01")
    r0 = Q(30, 46)
    assert Q("0.99")-err-Q("0.01")*r0 > Q("0.98")
    assert Q("0.99")-err-Q("0.01")*r0-r0**2 > Q("0.55")
    assert 46 < Q("0.55")*97
    assert Q("2.01")*29/46 < Q("1.28")
    assert Q("2.01")*16/33 < 1
    assert (Q("0.99")-Q("0.01")*Q("1.28")-err)/Q("1.28") > Q(1, 2)
    assert 966*cap**2*Q(521, 2*32**2) < 112
    assert sufficient(Q(1, 50)) == Q(1, 2**32768)
    assert sufficient(1) == sufficient(Q(1))
    assert certificate(4, 1) == certificate(4, Q(1))
    multiple()
    print("[1/50,1] sufficient step 2^(-32768). All comparisons passed.")


if __name__ == "__main__":
    check()
