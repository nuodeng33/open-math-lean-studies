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
unk=(V,I,J,q)
E=[H[23],lo[10]-Z*lo[9],lo[7],lo[11]]
targets={str(i):H[i] for i in (15,17,18,19)}
targets.update({'L'+str(i):lo[i] for i in (3,5,6,9)})
targets["L9sharp"]=lo[9]-B/(2+(2*D-U)*Z-F)*H[19]
params=(A,K,R,P,L,t)
from sympy import linear_eq_to_matrix
from sympy.solvers.solveset import NonlinearError
for axis in (A,K):
 o={v:0 for v in params if v!=axis}
 eq=[factor(z.xreplace(o).subs(q,0)) for z in E]
 print("MF865_AXIS_EQ",axis,eq,flush=True)
 try:
  C,bb=linear_eq_to_matrix(eq[:3],(V,I,J))
  zz=list(C.inv(method='DM')*bb)
  sol={v:cancel(w) for v,w in zip((V,I,J),zz)}
  sol[q]=0
  print("MF865_EXACT_BASELINE",axis,sol,flush=True)
  print("MF865_CHECK_ALL",axis,[factor(z.xreplace(o).subs(sol,simultaneous=True)) for z in E],flush=True)
  for name,z in targets.items():
   print("MF865_EXACT_AXIS_READOUT",axis,name,factor(z.xreplace(o).subs(sol,simultaneous=True)),flush=True)
  # implicit derivatives of the full, genuine four-row recovery
  point=lambda p: p.xreplace(o).subs(sol,simultaneous=True)
  mat=Matrix(E).jacobian(unk).applyfunc(lambda z:factor(point(z)))
  de=factor(mat.det())
  print('MF866_RECOVERY_DETERMINANT',axis,de,flush=True)
  mi=mat.inv(method='DM')
  for x in o:
   du=(-mi*Matrix([point(z.diff(x)) for z in E])).applyfunc(cancel)
   assert all(cancel(z)==0 for z in mat*du+Matrix([point(z.diff(x)) for z in E]))
   for name,z in targets.items():
    j=factor(point(z.diff(x))+sum(point(z.diff(u))*v for u,v in zip(unk,du)))
    if j!=0:print('MF866_TRANSVERSE',axis,x,name,j,flush=True)
 except (ValueError,NonlinearError) as exc:print("MF865_SOLVE_STATUS",axis,str(exc),flush=True)
