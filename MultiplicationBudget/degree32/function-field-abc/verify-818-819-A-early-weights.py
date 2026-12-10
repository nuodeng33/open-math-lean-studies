from pathlib import Path
from fractions import Fraction as Q
from sympy import sympify, symbols, expand

A,B,U=symbols('A B U')
def terms(path, tag):
    for line in Path(path).read_text().splitlines():
        if line.startswith(tag):
            yield line[len(tag)+1:]
j2={}
for line in terms('mf818-Lunit-h25-A-axis-lambda-geometry.log','MF818_EXACT_PURE_A_AXIS_LAMBDA_GEOMETRY'):
    name,col,expr=line.split(maxsplit=2)
    j2[name,col]=sympify(expr)
j3={}
for line in terms('mf819-Lunit-h25-A-axis-weighted-geometry.log','MF819_GEOMETRY_WEIGHT_AXIS'):
    name,P,L,expr=line.split(maxsplit=3)
    j3[name,int(P),int(L)]=sympify(expr)
for calc, known in [
    (j2['Cprime','PP'],0),(j2['Cprime','q'],-12*A**3*B*U),
    (j2['Cprime','LL']/2,A**2*U/4),
    (j2['C9','PP'],3*A**2*B*U/2),(j2['C9','q'],-37*A**2*B*U/2),
    (j2['C9','LL']/2,2*A**4*B*U),
    (j2['C11','PP'],A*U),(j2['H17','PP'],6*A*U),
    (j3['H17',3,0],U),(j3['C11',3,0],2*U/3),
    (j3['C9',3,0],4*A*B*U),(j3['C9',2,1].subs(A,0),11*U/4),
    (j3['Cprime',3,0],0),(j3['Cprime',2,1],8*A*U),(j3['Cprime',4,0],-U),
]:
    if expand(calc-known)!=0:
        raise ArithmeticError((calc,known))
vertices=[(Q(0),Q(0)),(Q(2,5),Q(8,15)),(Q(2,5),Q(4,5))]
def require(gap):
    vals=[]
    for e,m in vertices:
        l=2*e; f=2-e; d=2*m-l; V=l+2*m
        vals.append(gap(m,l,f,d,V))
    if min(vals)<0 or max(vals)<=0:
        raise ArithmeticError(vals)
for gap in [
    lambda m,l,f,d,V: f-2*m, lambda m,l,f,d,V: l-m,
    lambda m,l,f,d,V: 4-4*m, lambda m,l,f,d,V: d,
    lambda m,l,f,d,V: 3*m+d-V, lambda m,l,f,d,V: 2*l+4*d-V,
    lambda m,l,f,d,V: 2*l+d+f-V, lambda m,l,f,d,V: 2*l+2*d+m-V,
    lambda m,l,f,d,V: 3*l+2*d-V, lambda m,l,f,d,V: 4*m-V,
    lambda m,l,f,d,V: l+m+f-4*m,
    lambda m,l,f,d,V: 2*l+m+d-4*m, lambda m,l,f,d,V: 2*l+m+3*d-4*m,
]:
    require(gap)
L9=Q(-1,2)+Q(11,4)
Cp=Q(1,4)+10+Q(1,3)-8-1
if L9!=Q(9,4) or Cp!=Q(19,12) or Cp+2*L9!=Q(73,12):
    raise ArithmeticError("leading amplitudes")
print('MF818_819_TRUE_A_EARLY_LOW7_COEFFICIENT_AND_WEIGHTS_OK')
