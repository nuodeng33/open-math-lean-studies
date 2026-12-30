"""Exact finite checks of the numerical statements. No claim of geometric validation."""
from math import comb, factorial

def one_block():
    ranks = [comb(18+min(j,20-j), min(j,20-j)) for j in range(21)]
    assert sum(ranks) == comb(29,10)+comb(28,9) == 26936910
    assert 2*(sum(ranks)-1)+2**21 == 55970970
    print("symmetric powers:", ranks)
    print("lower bound on even Ext:", 2*(sum(ranks)-1)+2**21)
    print("top ten-factor coefficient:", factorial(20)//2**10)


def signed_background():
    # x represents L-1. Truncate at x^42.
    for q in range(1,8):
        for t in (1,3,37):
            d = 42
            coefficients = [d*((q+1)*comb(q*t,j)-q*comb((q+1)*t,j)) for j in range(d+1)]
            assert coefficients[:2] == [d,0]
            m = max(map(abs,coefficients))+1
            for j,b in enumerate(coefficients[2:],2):
                assert m-b>=0 and m+b>=0
                for plus,minus in ((1,0),(13,12),(-8,-9)):
                    assert b+(m-b)*plus+(m+b)*minus == m*(plus+minus)
    print("signed background: all coefficient checks passed")


if __name__ == "__main__":
    one_block()
    signed_background()
