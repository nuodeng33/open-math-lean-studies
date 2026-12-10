from pathlib import Path
from sympy import symbols,expand,Poly,Matrix,factor,cancel
from math import prod
import sys,pickle
scope=Path(sys.argv[1])
A,R,P,K,I,J,V,D,W,q,L,K0,U,B=symbols('A RR PP KK11 II JJ VV DD WW SS LL KK U B')
t,Z=symbols('t Z')
H,_,_,_,ys=pickle.load(open('mf823-q-falls-high-frozen.pkl','rb'))
_,low=pickle.load(open('full-late-axis-total-two.pkl','rb'))
F,G=ys[2],ys[5]
lo=low
for n in (17,18,15):
 assert Poly(H[n],W).degree()<=1
 H[n]=expand(t*H[n].subs(W,0)+H[n].diff(W))
base={P:0,K:0,t:0,L:0,R:0,I:0,J:0,q:0,V:A*(3*D-U)}
late={z:0 for n,z in ys.items() if n not in (2,3,5)}
late[K0]=0
def at(expr):
 return cancel(expr.subs(late,simultaneous=True).subs(base,simultaneous=True))
eq=[H[19],H[23],H[18],lo[7],lo[10]-Z*lo[9],H[15]+4*H[17],lo[6],lo[11]-B*H[23]]
xs=(K,V,t,I,J,L,R,q)
M=Matrix(eq).jacobian(xs).applyfunc(at)
print('MF895_LATE_AXIS_PIVOT_CLOSED',factor(M.subs({F:0,G:0,Z:0,D:2*U/5},simultaneous=True).det()),flush=True)
C0=lo[3]+5*B*H[17]
Mi=M.inv(method='DM')
pvec=(-Mi*Matrix([at(z.diff(P)) for z in eq])).applyfunc(cancel)
lam=(Mi.T*Matrix([at(C0.diff(x)) for x in xs])).applyfunc(cancel)
print('MF900_FIRST_P_AND_ADJOINT',tuple(pvec),tuple(lam),flush=True)
pd=dict(zip((P,)+xs,(1,)+tuple(pvec)))
for y in (ys[4],ys[7]):
 lv=(-Mi*Matrix([at(z.diff(y)) for z in eq])).applyfunc(cancel)
 ld=dict(zip((y,)+xs,(1,)+tuple(lv)))
 def mix(z):
  return cancel(sum(at(z.diff(u,v))*a*b for u,a in pd.items() for v,b in ld.items() if a and b))
 ans=cancel(mix(C0)-(lam.T*Matrix([mix(z) for z in eq]))[0])
 print('MF900_TRUE_MIXED_P_LATE_C',y,factor(ans),flush=True)
 assert ans==0
