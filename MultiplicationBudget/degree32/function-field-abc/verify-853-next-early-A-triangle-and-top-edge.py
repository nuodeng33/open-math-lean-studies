"""Intersect the exact faces at all three vertices of the early-A triangle."""
from pathlib import Path
from sympy import Poly,sympify,symbols,cancel,factor,expand
L,P,S,q,d,F,G,Z,f4,f6,f7,f9,kap,b,U=symbols("L0 P0 S0 q0 delta0 f0 g0 z0 w4 w6 w7 w9 wk B U")
v=(L,P,S,q,d,F,G,Z,f4,f6,f7,f9,kap)
local={str(x):x for x in (*v,b,U)}
import sys
root=Path(sys.argv[1]) if len(sys.argv)>1 else Path('/tmp')
weights=((6,3,0,9,3,2,2,2,10,12,10,12,12),(3,2,1,5,3,1,1,1,5,6,5,6,6),(6,3,0,9,3,1,1,1,8,9,8,9,9))
paths=tuple(root/d/'run.log' for d in ('mf851-Lunit-h25-early-A-S-axis-third-vertex','mf850-Lunit-h25-early-A-weak-gap-upper-end','mf852-Lunit-h25-early-A-S-axis-e-three-halves'))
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
top={}
for name,targets,want in (('C9sharp',(12,7,12),9*U*L*P**2/4),('Cprime',(12,8,12),19*U*P**4/12)):
    out=[]
    for j,(path,wt) in enumerate(zip(paths,targets)):
        if j==1 and name=='C9sharp':
            c,h=parse(path,'C9star'),parse(path,'H15')
            d0=3
            mod=Poly(b*P*(U*Z-5*F)/10,*v)
            expr={k:c[k]-mod*h.get(k-d0,Poly(0,*v)) for k in range(1,wt+1)}
        else:
            expr=parse(path,name)
        assert all(expr[k].is_zero for k in range(1,wt)),(j,name)
        out.append(common_face(expr[wt],targets))
        if j==0: expr_first[name]=expr[wt]
        if j==1: top[name]=expr[wt]
    assert out[0]==out[1]==out[2]
    edge=face(top[name],weights[2],targets[2]).as_expr()
    assert expand(edge-out[0].as_expr()) == (0 if name=='C9sharp' else -b*P*f9)
    print(name,'TOP_EDGE',factor(edge))
    top[name]=edge
    # The side e=6/5 uses only the first two vertices.
    assert face(face(expr_first[name],weights[0],targets[0]),weights[1],targets[1])==out[0]

    face0=out[0].as_expr()
    z=cancel(face0.subs({S:-3*U*P**2/L,q:-L*P/(6*b),d:-U*P**3/(3*L)},simultaneous=True))
    assert z==want
    print(name,'FACE',factor(face0),'AFTER_TRUE_HIGH',z)

# At 3m=6−e, use only λS and λδ from the true high rows initially.
subs0={S:-3*U*P**2/L,d:-U*P**3/(3*L)}
l7=cancel((top['Cprime']-(-2*P**2/L)*top['C9sharp']).subs(subs0))
c11=-2*b*U*P**2*q/L-U*P**3/3+b*f9
qsol= -77*L*P/(24*b)
bFsol=-73*U*P**3/12
assert cancel(l7.subs({q:qsol,f9:bFsol/b},simultaneous=True))==0
assert cancel(c11.subs({q:qsol,f9:bFsol/b},simultaneous=True))==0
assert cancel(top['C9sharp'].subs(q,qsol)) == -55*U*L*P**2/8
print('TOP_EDGE_C11_L7 determinant nonzero, q solution',qsol,'L9',-55*U*L*P**2/8)
