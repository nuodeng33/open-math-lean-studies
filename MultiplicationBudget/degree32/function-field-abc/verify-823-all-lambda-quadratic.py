from fractions import Fraction as Q
from pathlib import Path
from sympy import symbols, sympify, cancel
b,u,l=symbols('B U LL')
tag='MF823_GEOMETRY_QUADRATIC_ALL_LAMBDA '
tab={}
for line in Path('mf823-Lunit-h25-exact-lambda-geometry-quadratic.log').read_text().splitlines():
    if line.startswith(tag):
        k,i,j,s=line[len(tag):].split(maxsplit=3)
        tab[k,int(i),int(j)]=sympify(s)
for k in ['H17','C11','Cprime']:
    if any(tab[k,i,j]!=0 for i,j in [(2,0),(1,1),(0,2)]):
        raise ArithmeticError(k)
for i,j,v in [(2,0,3*u),(1,1,-6*u),(0,2,4*u)]:
    if cancel(tab['H15',i,j].subs(l,0)-v)!=0:
        raise ArithmeticError((i,j,v))
if cancel(tab['C9',2,0].diff(l).subs(l,0)-11*u/4)!=0:
    raise ArithmeticError('C9 lambda P2')
if tab['C9',1,1].subs(l,0)!=3*b*u or tab['C9',0,2].subs(l,0)!=-2*b*u:
    raise ArithmeticError('C9 closed geometry')
vertices=((0,0),(0,1),(1,1))  # (l,m); e=l/2
for h in [
    lambda l,m,d,f: d-m,lambda l,m,d,f: f-d,
    lambda l,m,d,f: 4-4*m,lambda l,m,d,f: 2*l+m+d-3*m,
    lambda l,m,d,f: 2*m+d-3*m,lambda l,m,d,f: 3*m-(l+2*m),
]:
    gaps=[h(Q(l),Q(m),2*Q(m)-Q(l),2-Q(l,2)) for l,m in vertices]
    if min(gaps)<0 or max(gaps)<=0:
        raise ArithmeticError(gaps)
print('MF823_ALL_LAMBDA_QUADRATIC_AND_TRUE_EVEN_POLE_WEIGHTS_OK')
