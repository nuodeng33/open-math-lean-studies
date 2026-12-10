from pathlib import Path
from sympy import Rational, symbols, cancel, sympify
l,b,u=symbols('LL B U')
tag='MF826_GEOMETRY_FREEZE_ALL_LAMBDA '
table={}
for line in Path('mf826-Lunit-h25-all-lambda-freeze-geometry.log').read_text().splitlines():
    if line.startswith(tag):
        nm,x,f,c=line[len(tag):].split(maxsplit=3)
        table[nm,x,f]=sympify(c)
for x in ('PP','q'):
    for key in ['H15','C9']:
        if any(table[key,x,f]!=0 for f in ('A','F','G','Z','delta')):
            raise ArithmeticError((key,x))
    for key in ['H17','C11']:
        g=table[key,x,'G']
        if any(cancel(table[key,x,f]-v)!=0 for f,v in
            [('A',3*u*g),('F',-2*u*g),('Z',0),('delta',0)]):
            raise ArithmeticError((key,x,'S proportionality'))
if cancel(table['H17','PP','G']-2*l)!=0:
    raise ArithmeticError('H17 P')
if cancel(table['C11','PP','G'].diff(l).subs(l,0)-Rational(1,3))!=0:
    raise ArithmeticError('C11 P')
print('MF826_FREEZE_GEOMETRY_ALL_LAMBDA_EXACT_IDENTITIES_OK')
