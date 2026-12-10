from fractions import Fraction as Q
for h in [
    lambda e,m,l,f,V: 4-2*m,lambda e,m,l,f,V: 6-e-3*m,
    lambda e,m,l,f,V: 3*m+f-V,lambda e,m,l,f,V: 2*f-m,
    lambda e,m,l,f,V: 4+m-3*m,lambda e,m,l,f,V: 4+l+f-V,
    lambda e,m,l,f,V: 4+m+f-V,lambda e,m,l,f,V: 6-e+m-V,
    lambda e,m,l,f,V: 4*m-V,lambda e,m,l,f,V: 4+l-3*m,
    lambda e,m,l,f,V: 2*l+m+f-V,
]:
    vals=[]
    for e in (Q(0),Q(6,5)):
        m=1+e/2
        vals.append(h(e,m,2*e,2-e,2*e+2*m))
    if min(vals)<0 or max(vals)<=0:
        raise ArithmeticError(vals)
print('MF825_STRICT_FIRST_FREEZE_BOUNDARY_WEIGHT_GAPS_OK')
