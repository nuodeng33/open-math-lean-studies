from fractions import Fraction as Q
# The closure of 0<2e<m<1+e/2.
vertices=((Q(0),Q(0)),(Q(0),Q(1)),(Q(2,3),Q(4,3)))
for h in [
    lambda e,m: 2-e-(2*m-2*e),
    lambda e,m: 2*m-2*e-m,
    lambda e,m: m-2*e,
    lambda e,m: 4-3*m,
    lambda e,m: 3*m-(2*e+2*m),
    lambda e,m: 4*m-3*m,
]:
    gaps=[h(e,m) for e,m in vertices]
    if min(gaps)<0 or max(gaps)<=0:
        raise ArithmeticError(gaps)
print('MF824_STRICT_BELOW_FREEZE_AFFINE_PARTITION_OK')
