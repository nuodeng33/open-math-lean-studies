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

C=low[3]+5*B*h[17]
M=Matrix([[at(r.diff(v)) for v in unk] for r in rows])
Mi=M.inv(method='DM')
cp=Matrix([[at(C.diff(v)) for v in unk]])
p0=-Mi*Matrix([at(r.diff(P)) for r in rows])
assert cancel(at(C.diff(P))+(cp*p0)[0])==0
print('MF774_FULL_C_LINEAR_ZERO',flush=True)
grad=Matrix([[at(h[17].diff(v)) for v in unk]])
coef=grad*Mi
print('MF774_H17_RAW_GRADIENT',grad,flush=True)
for ell in ls:
    term=cancel(at(h[17].diff(ell))-(coef*Matrix([at(r.diff(ell)) for r in rows]))[0])
    print('MF774_H17_PURE_RECOVERED',ell,factor(term),flush=True)
    assert term==0

