from fractions import Fraction as Q
from pathlib import Path
from sympy import symbols, expand, sympify

A,b,U,p,l,t=symbols('A B U P LL delta')
log=Path('mf820-Lunit-h25-A-axis-H15-quadratic.log').read_text().splitlines()
tag='MF820_GEOMETRY_WEIGHT_AXIS H15 2 0 '
terms=[sympify(line[len(tag):]) for line in log if line.startswith(tag)]
if terms!=[3*U]:
    raise ArithmeticError(terms)
c9=b*A*(15*l*t+3*U*l*p*A)/2+4*b*U*A*p**3
h17=-15*l*t+6*U*l*p*A+U*p**3
h15=3*U*(l*A+p**2)
if expand(c9+b*A*h17/2-3*b*A*p*h15/2)!=0:
    raise ArithmeticError("true-equation normalization")
# Open triangle e<m<min(1,2e); use affine gaps over its closure.
verts=((Q(0),Q(0)),(Q(1,2),Q(1)),(Q(1),Q(1)))
for gap in [
    lambda m,l,f,d,V: f-m, lambda m,l,f,d,V: l-m,
    lambda m,l,f,d,V: 4-4*m, lambda m,l,f,d,V: d,
    lambda m,l,f,d,V: 2*l+4*d-V, lambda m,l,f,d,V: 3*l+2*d-V,
    lambda m,l,f,d,V: l+m+f-V, lambda m,l,f,d,V: 4*m-V,
    lambda m,l,f,d,V: 5*m-V, lambda m,l,f,d,V: 3*m+d+f-V,
    lambda m,l,f,d,V: 4*m+2*d-V, lambda m,l,f,d,V: 3*m+f-4*m,
]:
    gaps=[gap(m,2*e,2-e,2*m-2*e,2*e+2*m) for e,m in verts]
    if min(gaps)<0 or max(gaps)<=0:
        raise ArithmeticError(gaps)
print('MF820_TRUE_LOW9_NORMALIZATION_AND_TRIANGLE_OK')
