from pathlib import Path
from sympy import symbols,expand,Poly,Matrix,factor,cancel
from math import prod
import sys,pickle
scope=Path(sys.argv[1])
A,R,P,K,I,J,V,D,W,q,L,K0,U,B=symbols('A RR PP KK11 II JJ VV DD WW SS LL KK U B')
t,Z=symbols('t Z')
H,_,_,_,ys=pickle.load(open('mf823-q-falls-high-frozen.pkl','rb'))
_,low=pickle.load(open('full-generic-p-weight-one.pkl','rb'))
F,G=ys[2],ys[5]
late={z:0 for n,z in ys.items() if n not in (2,3,5)}
late[K0]=0
H={n:expand(z.subs(late,simultaneous=True)) for n,z in H.items()}
lo={n:expand(z.subs(late,simultaneous=True)) for n,z in low.items()}
for n in (17,18,15):
 assert Poly(H[n],W).degree()<=1
 H[n]=expand(t*H[n].subs(W,0)+H[n].diff(W))
base={P:0,K:0,t:0,L:0,R:0,I:0,J:0,q:0,V:A*(3*D-U)}
def at(expr):return cancel(expr.subs(base,simultaneous=True))
six=[H[19],H[23],lo[7],lo[10]-Z*lo[9],lo[6],lo[11]-B*H[23]]
xs=(K,V,I,J,R,q)
M=Matrix(six).jacobian(xs).applyfunc(at)
prime=(-M.inv(method='DM')*Matrix([at(z.diff(P)) for z in six])).applyfunc(cancel)
print('MF894_GENERIC_EXACT_RAW_FIRST_N6',tuple(prime),flush=True)
C=lo[3]+5*B*H[17]
d=cancel(at(C.diff(P))+sum(at(C.diff(x))*v for x,v in zip(xs,prime)))
print('MF894_GENERIC_EXACT_RAW_C_FIRST',factor(d),flush=True)
assert d==0
