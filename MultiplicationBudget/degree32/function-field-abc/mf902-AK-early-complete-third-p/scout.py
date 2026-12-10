from pathlib import Path
from sympy import symbols,expand,Poly,Matrix,factor,cancel
from math import prod
import sys,pickle
scope=Path(sys.argv[1])
A,R,P,K,I,J,V,D,W,q,L,K0,U,B=symbols('A RR PP KK11 II JJ VV DD WW SS LL KK U B')
t,Z=symbols('t Z')
H,_,_,_,ys=pickle.load(open('mf823-q-falls-high-frozen.pkl','rb'))
_,low=pickle.load(open('full-generic-p-weight-three.pkl','rb'))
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
rows=[H[19],H[23],H[18],lo[7],lo[10]-Z*lo[9],H[15]+4*H[17],lo[6],lo[11]-B*H[23]]
xs=(K,V,t,I,J,L,R,q)
M=Matrix(rows).jacobian(xs).applyfunc(at)
inv=M.inv(method='DM')
v=(-inv*Matrix([at(z.diff(P)) for z in rows])).applyfunc(cancel)
print('MF899_GENERIC_ACTUAL_FIRST',tuple(v),flush=True)
ss={x:base[x]+P*f for x,f in zip(xs,v)}
def jet(z,k):return cancel(expand(z.subs(ss,simultaneous=True)).coeff(P,k))
rhs=Matrix([jet(z,2) for z in rows])
print('MF899_RAW_SECOND_ROWS_READY',flush=True)
v2=(-inv*rhs).applyfunc(cancel)
C=lo[3]+5*B*H[17]
ccd=cancel(jet(C,2)+sum(at(C.diff(x))*w for x,w in zip(xs,v2)))
print('MF899_COMPLETE_GENERIC_C_SECOND',factor(ccd),flush=True)

assert ccd==0
ss={x:base[x]+P*y+P**2*z for x,y,z in zip(xs,v,v2)}
rhs3=Matrix([jet(z,3) for z in rows])
print('MF902_RAW_THIRD_ROWS_READY',flush=True)
v3=(-inv*rhs3).applyfunc(cancel)
c3=cancel(jet(C,3)+sum(at(C.diff(x))*w for x,w in zip(xs,v3)))
print('MF902_COMPLETE_GENERIC_C_THIRD',factor(c3),flush=True)
assert not cancel(c3/A**3).has(A)
