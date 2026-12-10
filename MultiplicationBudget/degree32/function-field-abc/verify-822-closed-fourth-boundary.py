from pathlib import Path
from fractions import Fraction as Q
from sympy import symbols, sympify
U=symbols('U')
p=Path('mf822-Lunit-h25-closed-fourth-equals-m.log')
tag='MF822_GEOMETRY_WEIGHT_AXIS Cprime '
out={}
for s in p.read_text().splitlines():
    if s.startswith(tag):
        i,j,c=s[len(tag):].split(maxsplit=2)
        out[int(i),int(j)]=sympify(c)
if out!={(4,0):-U,(3,1):0,(2,2):0,(1,3):0,(0,4):0}:
    raise ArithmeticError(out)
for h in [
    lambda e: 4-6*e, lambda e: 2-3*e, lambda e: 4+2*e-8*e,
    lambda e: 4+4*e-8*e, lambda e: 6-e+2*e-8*e,
]:
    v=(h(Q(0)),h(Q(2,3)))
    if min(v)<0 or max(v)<=0:
        raise ArithmeticError(v)
print('MF822_CLOSED_FOURTH_AND_M_EQUALS_LAMBDA_WEIGHTS_OK')
