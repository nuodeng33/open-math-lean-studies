"""Intersect the exact faces at all three vertices of the early-A triangle."""
from pathlib import Path
from sympy import Poly,sympify,symbols,cancel,factor
L,P,S,q,d,F,G,Z,f4,f6,f7,f9,kap,b,U=symbols("L0 P0 S0 q0 delta0 f0 g0 z0 w4 w6 w7 w9 wk B U")
v=(L,P,S,q,d,F,G,Z,f4,f6,f7,f9,kap)
local={str(x):x for x in (*v,b,U)}
weights=((2,1,0,3,1,1,1,1,4,5,4,5,5),(3,2,1,5,3,1,1,1,5,6,5,6,6),(6,3,0,9,3,2,2,2,10,12,10,12,12))
import sys
paths=tuple(Path(sys.argv[1])/d/'run.log' for d in ('mf849-Lunit-h25-early-A-arbitrary-S-lower-end','mf850-Lunit-h25-early-A-weak-gap-upper-end','mf851-Lunit-h25-early-A-S-axis-third-vertex'))
def parse(path,name):
    ret={}
    for line in path.read_text().splitlines():
        if f'WEIGHTED {name} ' not in line: continue
        _,_,k,z=line.split(' ',3)
        ret[int(k)]=Poly(sympify(z,locals=local).expand(),*v)
    return ret
def face(p,w,t):
    return Poly.from_dict({a:c for a,c in p.terms() if c and sum(x*y for x,y in zip(a,w))==t},*v)
def common_face(poly,target):
    for w,t in zip(weights,target):poly=face(poly,w,t)
    return poly
for name,targets,want in (('C9sharp',(4,7,12),9*U*L*P**2/4),('Cprime',(4,8,12),19*U*P**4/12)):
    out=[]
    for j,(path,wt) in enumerate(zip(paths,targets)):
        if j<2 and name=='C9sharp':
            c,h=parse(path,'C9star'),parse(path,'H15')
            d0=2 if j==0 else 3
            mod=Poly(b*P*(U*Z-5*F)/10,*v)
            expr={k:c[k]-mod*h.get(k-d0,Poly(0,*v)) for k in range(1,wt+1)}
        else:
            expr=parse(path,name)
        assert all(expr[k].is_zero for k in range(1,wt)),(j,name)
        out.append(common_face(expr[wt],targets))
    assert out[0]==out[1]==out[2]
    face0=out[0].as_expr()
    z=cancel(face0.subs({S:-3*U*P**2/L,q:-L*P/(6*b),d:-U*P**3/(3*L)},simultaneous=True))
    assert z==want
    print(name,'FACE',factor(face0),'AFTER_TRUE_HIGH',z)
