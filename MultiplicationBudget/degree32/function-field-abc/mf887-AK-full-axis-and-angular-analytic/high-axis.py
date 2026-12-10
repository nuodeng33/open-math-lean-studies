from pathlib import Path
from sympy import symbols,expand,Poly,Matrix,factor,cancel
from math import prod
import sys,pickle
scope=Path(sys.argv[1])
A,R,P,K,I,J,V,D,W,q,L,K0,U,B=symbols('A RR PP KK11 II JJ VV DD WW SS LL KK U B')
t,Z=symbols('t Z')
H,_,_,_,ys=pickle.load(open('mf823-q-falls-high-frozen.pkl','rb'))
_,low=pickle.load(open('mf824-q-falls-low-D-fixed.pkl','rb'))
F,G=ys[2],ys[5]
late={z:0 for n,z in ys.items() if n not in (2,3,5)}
late[K0]=0
H={n:expand(z.subs(late,simultaneous=True)) for n,z in H.items()}
lo={n:expand(z.subs(late,simultaneous=True)) for n,z in low.items()}
for n in (17,18,15):
 assert Poly(H[n],W).degree()<=1
 H[n]=expand(t*H[n].subs(W,0)+H[n].diff(W))
base={P:0,K:0,t:0,L:0,R:0,I:0,J:0,q:0,V:A*(3*D-U)}
selected=[H[18],H[15]+4*H[17],H[17]]
def at(expr):return factor(expr.subs(base,simultaneous=True))
assert all(at(z)==0 for z in selected)
for z in selected:
 assert all(at(z.diff(x))==0 for x in (P,K,I,J,V,R,q))
M=Matrix(selected[:2]).jacobian((t,L)).applyfunc(at)
closed=factor(M.subs({F:0,G:0,Z:0,D:2*U/5},simultaneous=True).det()/A**3)
print('MF887_H18_T_LINEAR_SCALED_DETERMINANT',closed,flush=True)
assert closed==9*U
print('MF887_HIGH_AXIS_FIRST_DERIVATIVES_PASS',flush=True)
