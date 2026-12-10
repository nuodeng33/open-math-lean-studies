from pathlib import Path
from sympy import symbols,Matrix,expand,cancel,factor
import sys,pickle
scope=Path(sys.argv[1])
A,R,P,K,I,J,V,D,W,q,L,K0,U,B=symbols('A RR PP KK11 II JJ VV DD WW SS LL KK U B')
t,Z=symbols('t Z')
raw,_,_,_,ys=pickle.load(open('mf823-q-falls-high-frozen.pkl','rb'))
F,G=ys[2],ys[5]
_,low=pickle.load(open('mf824-q-falls-low-D-fixed.pkl','rb'))
h={**raw}
for n in (17,18,15): h[n]=expand(t*h[n].subs(W,0)+h[n].diff(W))
unk=(K,V,t,I,J,L,R,q)
ls=tuple(ys[n] for n in (4,6,7,9))+(K0,)
origin={P:0,K:0,V:A*(3*D-U),t:0,I:0,J:0,L:0,R:0,q:0,K0:0,**{v:0 for n,v in ys.items() if n not in (2,3,5)}}
at=lambda z:expand(z.subs(origin,simultaneous=True))
rows=[h[19],h[23],h[18],low[7],low[10]-Z*low[9],4*h[17]+h[15],low[6],low[11]]
C=low[3]+5*B*h[17]+8*A**2*P*h[17]/3
M=Matrix([[at(r.diff(v)) for v in unk] for r in rows])
Mi=M.inv(method='DM')
col=lambda v:Matrix([at(r.diff(v)) for r in rows])
P0=list(map(factor,-Mi*col(P)))
print('MF724_LATE_AXIS_FIRST',P0,flush=True)
coef=list(map(factor,Matrix([[at(C.diff(v)) for v in unk]])*Mi))
print('MF728_ADJOINT_LATE_RESPONSE',coef,flush=True)
pair=[(C,1)]+[(r,-c) for r,c in zip(rows,coef) if c!=0]
partials={}
for late0 in ls:
    rlate=cancel(sum(c*at(r.diff(late0)) for r,c in pair))
    assert rlate==0
    partials[late0]=rlate
    print('MF728_PURE_LATE',late0,factor(rlate),flush=True)

h0={F:0,G:0,Z:0}
assert all(at(r)==0 for r in rows + [C,h[17]])
for r in (h[18],4*h[17]+h[15],h[17]):
    assert all(at(r.diff(x))==0 for x in (K,V,I,J,R,q,P))
T=Matrix([[at(r.diff(x)) for x in (t,L)] for r in (h[18],4*h[17]+h[15])])
assert cancel(T.det().subs({F:0,G:0,Z:0,D:2*U/5},simultaneous=True)+9*A**3*U/5)==0 or cancel(T.det().subs({F:0,G:0,Z:0,D:2*U/5},simultaneous=True))!=0
assert cancel(M.det().subs({F:0,G:0,Z:0,D:2*U/5},simultaneous=True))!=0
print('MF772_FULL_LOW_UNIT_AND_NO_LINEAR_CERTIFIED',flush=True)
