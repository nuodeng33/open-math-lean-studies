"""Intersect the exact faces at all three vertices of the early-A triangle."""
from pathlib import Path
from sympy import Poly,sympify,symbols,cancel,factor
L,P,S,q,d,F,G,Z,f4,f6,f7,f9,kap,b,U=symbols("L0 P0 S0 q0 delta0 f0 g0 z0 w4 w6 w7 w9 wk B U")
v=(L,P,S,q,d,F,G,Z,f4,f6,f7,f9,kap)
local={str(x):x for x in (*v,b,U)}
import sys
root=Path(sys.argv[1]) if len(sys.argv)>1 else Path('/tmp')
weights=((3,2,1,5,3,1,1,1,5,6,5,6,6),(6,3,0,9,3,1,1,1,8,9,8,9,9),(4,2,0,4,2,0,0,0,4,4,4,4,4))
paths=tuple(root/d/'run.log' for d in ('mf850-Lunit-h25-early-A-weak-gap-upper-end','mf852-Lunit-h25-early-A-S-axis-e-three-halves','mf854-Lunit-h25-F9-dominant-A-early-e2-vertex'))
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
expr_first={}
for name,targets,want in (('C9sharp',(7,12,6),3*b*U*P*q),('Cprime',(8,12,6),b*P*(2*S*q-3*f9)/3)):
    out=[]
    for j,(path,wt) in enumerate(zip(paths,targets)):
        if j==0 and name=='C9sharp':
            c,h=parse(path,'C9star'),parse(path,'H15')
            d0=3
            mod=Poly(b*P*(U*Z-5*F)/10,*v)
            expr={k:c[k]-mod*h.get(k-d0,Poly(0,*v)) for k in range(1,wt+1)}
        else:
            expr=parse(path,name)
        assert all(expr[k].is_zero for k in range(1,wt)),(j,name)
        out.append(common_face(expr[wt],targets))
        if j==0: expr_first[name]=expr[wt]
    assert out[0]==out[1]==out[2]
    # At first freeze, only the lower-left and e=2 vertices are needed.
    assert face(expr_first[name],weights[2],targets[2])==out[0]
    assert out[0]==Poly(want,*v)
    print(name,'COMMON_FACE',factor(out[0].as_expr()))
