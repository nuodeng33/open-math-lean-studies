"""Compare exact common faces for C9star and Cprime on m=3e−2."""
from pathlib import Path
from sympy import Poly, expand, sympify, symbols, factor, cancel
L,P,S,q,d,F,G,Z,f4,f6,f7,f9,kap,b,U=symbols("L0 P0 S0 q0 delta0 f0 g0 z0 w4 w6 w7 w9 wk B U")
v=(L,P,S,q,d,F,G,Z,f4,f6,f7,f9,kap)
local={str(x):x for x in (*v,b,U)}
lo=(2,1,0,3,1,1,1,1,4,5,4,5,5)
hi=(3,2,1,5,3,1,1,1,5,6,5,6,6)
import sys
a=Path(sys.argv[1]) / 'mf849-Lunit-h25-early-A-arbitrary-S-lower-end/run.log'
c=Path(sys.argv[1]) / 'mf850-Lunit-h25-early-A-weak-gap-upper-end/run.log'
def parse(path,name):
    out={}
    for line in path.read_text().splitlines():
        if f"WEIGHTED {name} " not in line:continue
        _,_,w,z=line.split(' ',3)
        out[int(w)]=Poly(sympify(z,locals=local).expand(),*v)
    return out
def face(p,w,target):
    return Poly.from_dict({ex:z for ex,z in p.terms() if sum(i*j for i,j in zip(w,ex))==target and z},*v)
for name,h,want in (('C9star',7,9*U*L*P**2/4),('Cprime',8,19*U*P**4/12)):
    a0,a1=parse(a,name),parse(c,name)
    assert set(a0)==set(range(1,5)) and set(a1)==set(range(1,9))
    assert all(a0[n].is_zero for n in range(1,4))
    low={n:expr.as_expr() for n,expr in a1.items() if n<h and not expr.is_zero}
    if low:
        print(name, "UPPER SUBTARGET",low);continue
    common=face(a0[4],hi,h)
    assert common==face(a1[h],lo,4)
    reduced=cancel(common.as_expr().subs({S:-3*U*P**2/L,q:-L*P/(6*b),d:-U*P**3/(3*L)},simultaneous=True))
    assert reduced==want
    print(name, "FACE",factor(common.as_expr()), "AFTER_TRUE_HIGH",reduced)
