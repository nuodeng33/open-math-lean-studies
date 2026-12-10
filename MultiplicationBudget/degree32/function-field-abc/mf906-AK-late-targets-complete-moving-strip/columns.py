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

_,fulllo=pickle.load(open('full-with-Y9-Y10-axis-one.pkl','rb'))
from sympy.polys.fields import field
from sympy.polys.domains import QQ
for n in (17,18,15):
 assert Poly(H[n],W).degree()<=1
 H[n]=expand(t*H[n].subs(W,0)+H[n].diff(W))
def eqs(lo):
 return [H[19],H[23],H[18],lo[7],lo[10]-Z*lo[9],H[15]+4*H[17],lo[6],lo[11]-B*H[23],lo[3]+5*B*H[17]]
a,p0,k0,l0,t0,r0,i0,j0,q0,v0,lp=symbols('a p k l tau rho i j qq v late')
sc={A:a,P:a*p0,K:a*k0,L:a*l0,t:a**2*t0,R:a**2*r0,I:a**2*i0,J:a**2*j0,q:a**2*q0,V:a*(v0+U/5)}
frozen={z:0 for n,z in ys.items() if n not in (2,3,5)};frozen[K0]=0
geom={x:0 for x in (A,P,K,L,t,R,I,J,q,V)}
weights=(2,1,3,2,2,3,3,2,3,3)
for xlate in (ys[4],ys[7],ys[6],ys[9],ys[10],K0):
 out=[]
 for j,(eq,wgt) in enumerate(zip(eqs(fulllo)+[H[17]],weights)):
  ext=(eq.diff(xlate).subs(frozen,simultaneous=True).subs(geom,simultaneous=True) if wgt==3 else 0)
  out.append(factor(ext))
 print('MF905_GENERIC_A_ZERO_LATE_COLUMN',xlate,out,flush=True)
 assert not any(out)
