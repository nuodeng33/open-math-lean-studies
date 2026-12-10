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
from itertools import combinations_with_replacement
unk=(V,I,J,q)
E=[H[23],lo[10]-Z*lo[9],lo[7],lo[11]]
targets={str(j):H[j] for j in (15,17,18,19)}
targets.update({'L'+str(j):lo[j] for j in (3,5,6,9)})
slow=(A,K,P,L)
free=(*slow,R,t)
o={v:0 for v in (*unk,*free)}
def at(z):return cancel(z.xreplace(o))
def der(z,*v):return at(z.xreplace({k:x for k,x in o.items() if k not in v}).diff(*v))
assert all(at(eq)==0 for eq in E)
M=Matrix([[der(eq,v) for v in unk] for eq in E])
print("MF857_AK_SMALL_FULL_FREEZE_PIVOT",factor(M.det()),flush=True)
inv=M.inv(method='DM')
direction={v:-inv*Matrix([der(eq,v) for eq in E]) for v in free}
grad={n:Matrix([[der(z,v) for v in unk]]) for n,z in targets.items()}
for n in ('19','L9'):
 row=targets[n]
 assert at(row)==0
 for v in free:
  val=factor(der(row,v)+(grad[n]*direction[v])[0])
  print('MF860_ARBITRARY_FREEZE_LINEAR',n,v,val,flush=True)
