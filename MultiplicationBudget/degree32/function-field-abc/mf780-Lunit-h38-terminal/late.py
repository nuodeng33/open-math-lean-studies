import sys,pickle
from pathlib import Path
from sympy import symbols,expand,Poly,Matrix,factor,cancel
from math import prod
scope=Path(sys.argv[1])
A,R,P,K,I,J,V,D,W,S,La,Kap,U,B=symbols('A RR PP KK11 II JJ VV DD WW SS LL KK U B')
q,t,Z=symbols('q t Z')
raw,_,_,_,ys=pickle.load(open('fast-q-exact-high.pkl','rb'))
source=(scope/'mf693-fast-q-frozen-source/low-jacobian.py').read_text()
source=source.replace("p0=Path(__file__).with_name('high.py')",f"p0=Path({str(scope/'mf693-fast-q-frozen-source/high.py')!r})")
source=source.replace('Out[n]=expand(sum(l0))','Out[n]=expand(sum(c*prod(x**j for x,j in zip(vs,e)) for e,c in out.items()))')
env={'__file__':str(scope/'mf693-fast-q-frozen-source/high.py')}
exec(source,env)
F,G=ys[2],ys[5]
late={v:0 for n,v in ys.items() if n not in (2,3,5)};late[Kap]=0
H={}
for n,r in raw.items():
    base=3 if n in (17,18,15) else 1
    z=[]
    for (a,b),c in Poly(r,W,S).terms():
        assert base-a-3*b>=0,(n,a,b)
        z.append(c*q**(base-a-3*b)*t**b)
    H[n]=expand(sum(z))
low=env['Out']


X=(R,K,I,J,V,t,La)
Es=[low[6],H[19],low[10]-Z*low[9],low[3],H[23],H[18],H[17]]
C=low[7]+(8*A-4*F-U*Z)*low[9]/4
ls=tuple(ys[n] for n in (4,6,7,9))+(Kap,)
origin={v:0 for v in (*X,P,q,*late)}
origin[V]=3*D
at=lambda z: cancel(z.subs(origin,simultaneous=True))
M=Matrix([[at(e.diff(v)) for v in X] for e in Es]); M0=M.subs(D,0)
grad=Matrix([[at(C.diff(v)) for v in X]])
c0=at(C)
print('MF779_FULL_C79_GEOMETRY_ZERO',factor(c0),flush=True)
assert c0==0
row=grad*M.inv(method='DM')
for v in (P,q):
 col=Matrix([at(e.diff(v)) for e in Es])
 j=cancel(at(C.diff(v))-(row*col)[0])
 print('MF779_FULL_C79_FIRST',v,factor(j),flush=True)
 assert j==0
row0=grad.subs(D,0)*M0.inv(method='DM')
for v in ls:
 col=Matrix([at(e.diff(v)).subs(D,0) for e in Es])
 j=cancel(at(C.diff(v)).subs(D,0)-(row0*col)[0])
 print('MF779_FULL_C79_LATE',v,factor(j),flush=True)
 assert j==0
print('MF780_LUNIT_C79_FULL_PURE_LATE_ZERO',flush=True)
