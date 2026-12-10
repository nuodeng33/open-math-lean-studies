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
a,p0,k0,l0,t0,r0,i0,j0,q0,v0=symbols('a p k l tau rho i j qq v')
sub={A:a,P:a*p0,K:a*k0,L:a*l0,t:a**2*t0,R:a**2*r0,I:a**2*i0,J:a**2*j0,q:a**2*q0,V:a*v0}
eqs=[('H19',H[19]),('H23',H[23]),('H18',H[18]),('L7',lo[7]),('L10-ZL9',lo[10]-Z*lo[9]),
     ('H15+4H17',H[15]+4*H[17]),('L6',lo[6]),('L11-bH23',lo[11]-B*H[23]),('L3+5bH17',lo[3]+5*B*H[17])]
from sympy import Rational,sympify
eqs.append(("H17",H[17]))
weights=[2,1,3,2,2,3,3,2,3,3]
frozen={F:0,G:0,Z:0}
full_log=Path(__file__).with_name('full-low-weight-audit.log')
import os
variant=os.environ.get('MF881_VARIANT','ALL')
assert variant in ('ALL','NONE','ONLY11','NO11')
dic={}
sy={str(x):x for x in (A,R,P,K,I,J,V,D,L,U,B,F,G,Z)}
for line in full_log.read_text().splitlines():
 if not line.startswith('MF877_FULL_MINUS_TRUNC '):continue
 left,right=line.split(' POLY ',1)
 _,n,j,_=left.split()
 dic[int(n),int(j)]=sympify(right,locals=sy)
assert len(dic)==21
comp={3:7,4:10,6:6,7:11,8:3}
na,np=0,3
E=[]
xs=[k0,v0,t0,i0,j0,l0,r0,q0]
for row,((name,eq),w) in enumerate(zip(eqs,weights)):
 if row in comp and (variant=="ALL" or variant=="ONLY11" and row==7 or variant=="NO11" and row!=7):
  eq+=sum((dic[comp[row],g] for g in range(4,w+na+1)),0)
 pol=Poly(eq.subs(frozen,simultaneous=True).subs(sub,simultaneous=True).subs(v0,v0+3*D-U),a)
 assert all(pol.nth(j)==0 for j in range(w))
 E.append([pol.nth(w+j) for j in range(na+1)])
Ms=[Matrix([E[i][j] for i in range(8)]).jacobian(xs).subs({x:0 for x in [p0]+xs}) for j in range(na+1)]
mid=Ms[0].det()
print('MF881_FULL8_PIVOT',mid,flush=True)
assert mid.subs({D:2*U/5,U:1,B:1})==10368
Mi=Ms[0].inv()
def multiply(U0,V0):
 out={}
 for (ai,pi),u in U0.items():
  for (aj,pj),v in V0.items():
   k=(ai+aj,pi+pj)
   if k[0]<=na and k[1]<=np:out[k]=out.get(k,0)+u*v
 return {k:cancel(v) for k,v in out.items() if v}

polys=[]
for components in E:
 row=[]
 for i,eq in enumerate(components):
  for mon,c in Poly(eq,p0,*xs).terms():
   if c and sum(mon)<=np:row.append((i,mon,c))
 polys.append(row)

def value(e,vals):
 out={}
 for i,mon,c in e:
  term={(i,mon[0]):c}
  for d,V1 in zip(mon[1:],vals):
   for k in range(d):
    term=multiply(term,V1)
    if not term:break
   if not term:break
  for k,x in term.items():out[k]=out.get(k,0)+x
 return {k:cancel(x) for k,x in out.items() if cancel(x)}

vals=[{} for _ in xs]
assert all(not value(e,vals).get((aexp,0),0) for e in polys[:8] for aexp in range(na+1))
for j in range(1,np+1):
 residual=[value(e,vals) for e in polys[:8]]
 state=[]
 for i in range(na+1):
  v=Matrix([x.get((i,j),0) for x in residual])
  for ii in range(1,i+1): v+=Ms[ii]*state[i-ii]
  state.append((-Mi*v).applyfunc(cancel))
 for i,s in enumerate(state):
  for h,v in enumerate(s):
   if v:vals[h][i,j]=v
 print('MF881_P_JET_DONE',j,flush=True)
assert all(not value(e,vals) for e in polys[:8])
out=value(polys[8],vals)
print('MF881_TRUE_C_TABLE',variant,out,flush=True)
print('MF885_TRUE_H17_TABLE',value(polys[9],vals),flush=True)
print('MF886_FACTORED_H17_P2',factor(value(polys[9],vals).get((0,2),0)),flush=True)
h17=value(polys[9],vals)
assert cancel(h17[0,2]-15*(5*D-2*U)*(8*D-3*U)/U)==0
assert h17[0,3].subs(D,2*U/5)==-5*U
