from pathlib import Path
from sys import argv
from sympy import symbols, sympify, factor, cancel
A,B,D,F,G,P,U,q,L=symbols('A B DD F G PP U q LL')
loc={str(x):x for x in (A,B,D,F,G,P,U,q,L)}
l1=Path(argv[1]).read_text().splitlines()
l2=Path(argv[2]).read_text().splitlines()
def select(lines,tag,n):
    d=next(v[len(tag+' '+n+' '):] for v in lines if v.startswith(tag+' '+n+' '))
    c,d=d.split(' ',1)
    assert sympify(c,locals=loc)==0
    return sympify(d,locals=loc)
h17,h15,l11=[select(l1,'MF781_LUNIT_H25_EXACT_BASE_FIRST',s) for s in ('h17','h15','l11')]
def combine(a,b,c):
    return L*(c-a/3)-2*B*q*b/3+B*(40*A-10*F)*q*a/15
def linear(c):
    return sum(a*b for a,b in zip(c,(P,q,L)))
assert cancel(combine(*map(linear,(h17,h15,l11))))==0
u,v,w=[select(l2,'MF754_LUNIT_TWOFIFTHS_REMAINDER',s) for s in ('h17','h15','l11')]
u,v,w=[r.subs({A:0,F:0,G:0}) for r in (u,v,w)]
assert cancel(combine(u,v,w)+2*B*U*q*(3*(P-q)**2+q**2)/3)==0
assert u==w==0
print('MF782_EXACT_QUADRATIC_CANCELLATION_AND_RESIDUE_CUBIC_OK',flush=True)
