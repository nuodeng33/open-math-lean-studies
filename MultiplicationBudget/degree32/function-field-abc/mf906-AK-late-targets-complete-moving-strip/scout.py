from pathlib import Path
from sympy import symbols,expand,Poly,Matrix,factor,cancel
from math import prod
import sys,pickle
scope=Path(sys.argv[1])
A,R,P,K,I,J,V,D,W,q,L,K0,U,B=symbols('A RR PP KK11 II JJ VV DD WW SS LL KK U B')
t,Z=symbols('t Z')
H,_,_,_,ys=pickle.load(open('mf823-q-falls-high-frozen.pkl','rb'))
_,low=pickle.load(open('full-with-Y9-Y10-axis-one.pkl','rb'))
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
rows=[('C',lo[3]+5*B*H[17]),('H17',H[17])]
cols=list(late)
for name,out in rows:
 grad=Matrix([at(out.diff(x)) for x in xs])
 multipliers=M.T.inv(method='DM')*grad
 for v in cols:
  res=factor(cancel(at(out.diff(v))-(multipliers.T*Matrix([at(z.diff(v)) for z in eq]))[0]))
  print('MF895_EXACT_LATE_AXIS_READOUT',name,v,res,flush=True)
