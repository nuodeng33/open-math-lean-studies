from pathlib import Path
from sympy import cancel, Rational as Q, sympify, symbols
k,p,u,f,g,w4,w7=symbols('K0 P0 U f0 g0 w4 w7')
tag='MF829_TRIPLE_TIE_CPRIME Cprime '
out={}
for line in Path('mf829-Lunit-h25-triple-tie-cancelling-L9-low7.log').read_text().splitlines():
    if line.startswith(tag):
        n,x=line[len(tag):].split(maxsplit=1)
        out[int(n)]=sympify(x)
if list(out)!=list(range(1,9)) or any(out[n]!=0 for n in range(1,8)):
    raise ArithmeticError('early coefficients')
expect=Q(55,12)*u*p**10/k**2 + (8*f**2*u**2-8*f*g*u-g**2)/(36*u)-Q(4,15)*u*w4+w7/3
if cancel(out[8]-expect)!=0:
    raise ArithmeticError('genuine low-seven amplitude')
print('MF829_FIRST_FREEZE_TIE_ORIGINAL_RESIDUE_QUADRATIC_OK')
