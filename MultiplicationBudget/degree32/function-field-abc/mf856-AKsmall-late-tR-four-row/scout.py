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
from sympy import QQ
from sympy.polys.rings import ring
# q is determined by the true low 11 equation, not set to zero.
unk=(V,I,J,q)
E=[H[23],lo[10]-Z*lo[9],lo[7],lo[11]]
targets={str(j):H[j] for j in (15,17,18,19)}
targets.update({'L'+str(j):lo[j] for j in (3,5,6,9)})
params=(A,K,R,P,L,t,F,G,Z)
zero={v:0 for v in (*unk,*params)}
M=Matrix([[cancel(eq.diff(v).xreplace(zero)) for v in unk] for eq in E])
print("MF856_AK_SMALL_FOUR_ROW_PIVOT",factor(M.det()),flush=True)
Q=QQ.frac_field(B,U,D,*params)
inv=[[Q.from_sympy(c) for c in line] for line in M.inv(method='DM').tolist()]
pr,eps=ring('eps',Q)
base={v:pr.zero for v in unk}
base.update({v:eps**(2 if v in (t,R) else 1)*pr(v) for v in params})
vs=tuple(base)
def comp(z):
 return [(m,Q.from_sympy(c)) for m,c in Poly(expand(z),*vs).terms()]
ce=[comp(z) for z in E]
def cap(z): return pr.from_dict({(n,):c for (n,),c in z.items() if n<=3})
def evalp(z):
 res=pr.zero
 for m,c in z:
  t0=pr(c)
  for v,k in zip(vs,m):
   if k:t0=cap(t0*base[v]**k)
   if not t0:break
  res+=t0
 return res
for n in range(1,4):
 delta=[evalp(r).get((n,),Q.zero) for r in ce]
 for v,row in zip(unk,inv):
  base[v]-=eps**n*sum(a*b for a,b in zip(row,delta))
 print("MF856_SOLVED",n,flush=True)
for n,z in targets.items():
 out=evalp(comp(z))
 for k in (1,2,3):
  print("MF856_T_R_LATE_WEIGHTED",n,k,factor(Q.to_sympy(out.get((k,),Q.zero))),flush=True)
