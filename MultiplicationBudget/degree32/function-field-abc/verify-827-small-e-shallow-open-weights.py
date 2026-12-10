from fractions import Fraction as Q
# The closure of 0<e<1, (6-e)/3 <= m < 2.
v=((Q(0),Q(2)),(Q(1),Q(5,3)),(Q(1),Q(2)))
for gap in [
    lambda e,m,l,f,V,T: 3*m+f-V,lambda e,m,l,f,V,T: 4+l-V,
    lambda e,m,l,f,V,T: 4+m-V,lambda e,m,l,f,V,T: 3*m+min(f,l)-V,
    lambda e,m,l,f,V,T: 4*m-V,lambda e,m,l,f,V,T: 8-m-T,
    lambda e,m,l,f,V,T: 3*m+2*f-T,lambda e,m,l,f,V,T: 5*m-l+f-T,
    lambda e,m,l,f,V,T: 2*l+m+2*f-T,lambda e,m,l,f,V,T: m+6-e-T,
    lambda e,m,l,f,V,T: l+2*m+f-T,lambda e,m,l,f,V,T: 6*m-l-T,
    lambda e,m,l,f,V,T: 4+m+min(l,f)-T,lambda e,m,l,f,V,T: 12-2*m-T,
]:
    gaps=[gap(e,m,2*e,2-e,6+e-m,4+2*e) for e,m in v]
    if min(gaps)<0 or max(gaps)<=0 or gaps[0]==gaps[1]==0:
        # The edge 3m=6-e may be included; the other two sides are open.
        raise ArithmeticError(gaps)
print('MF827_SMALL_E_TRUE_FEEDBACK_RATE_GAPS_OK')
