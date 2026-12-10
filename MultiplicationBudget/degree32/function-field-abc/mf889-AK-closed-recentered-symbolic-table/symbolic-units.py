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
eqs.append(('H17',H[17]))
weights=[2,1,3,2,2,3,3,2,3,3]; pweights=[1,1,2,1,1,2,1,1,0,2]
frozen={F:0,G:0,Z:0}
full_log=Path(__file__).with_name('full-low-weight-audit.log')
dic={}
sy={str(x):x for x in (A,R,P,K,I,J,V,D,L,U,B,F,G,Z)}
for line in full_log.read_text().splitlines():
 if not line.startswith('MF877_FULL_MINUS_TRUNC '):continue
 left,right=line.split(' POLY ',1);_,n,j,_=left.split()
 dic[int(n),int(j)]=sympify(right,locals=sy)
assert len(dic)==21
comp={3:7,4:10,6:6,7:11,8:3}
na,np=3,5
d0=symbols('angular'); dx=2*U/5+d0
xs=[k0,v0,t0,i0,j0,l0,r0,q0,d0]
extra={k0:p0*(k0+U/5),v0:3*dx-U+p0*(v0-3*U/5),
       t0:p0**2*t0,i0:p0*(i0+3),j0:p0*j0,l0:p0**2*(l0-1),r0:p0*r0,q0:p0*q0,D:dx}
polys=[]
for row,((name,eq),w,pw) in enumerate(zip(eqs,weights,pweights)):
 if row in comp: eq+=sum((dic[comp[row],g] for g in range(4,w+na+1)),0)
 pol=Poly(eq.subs(frozen,simultaneous=True).subs(sub,simultaneous=True),a)
 assert all(pol.nth(j)==0 for j in range(w))
 terms=[]
 for i in range(na+1):
  n=Poly(pol.nth(w+i).subs(extra,simultaneous=True),p0,*xs)
  assert all(not c or mon[0]>=pw for mon,c in n.terms()),(name,i)
  terms += [(i,(mon[0]-pw,*mon[1:]),c) for mon,c in n.terms() if c and sum(mon)-pw<=na+np]
 polys.append(terms)

def mul(X,Y):
 out={}
 for (ai,pi),u in X.items():
  for (aj,pj),v in Y.items():
   k=(ai+aj,pi+pj)
   if k[0]<=na and k[1]<=np:out[k]=out.get(k,0)+u*v
 return {k:cancel(v) for k,v in out.items() if v}

def value(e,vals):
 out={}
 for i,mon,c in e:
  if i>na or mon[0]>np:continue
  term={(i,mon[0]):c}
  for d,V1 in zip(mon[1:],vals):
   for k in range(d):
    term=mul(term,V1)
    if not term:break
   if not term:break
  for k,x in term.items():out[k]=out.get(k,0)+x
 return {k:cancel(x) for k,x in out.items() if cancel(x)}

idx=[0,1,2,3,4,5,6,7,9]
vals=[{} for _ in xs]
print('MF888_BASE',[(i,value(polys[i],vals).get((0,0),0)) for i in idx],flush=True)
assert all(not value(polys[i],vals).get((0,0),0) for i in idx)
M=Matrix([[sum(c for ai,mon,c in polys[i] if ai==0 and mon[0]==0 and mon[j+1]==1 and sum(mon)==1)
           for j in range(len(xs))] for i in idx])
print('MF888_RECENTERED_PIVOT',M.det(),flush=True)
Mi=M.inv()
for total in range(1,na+np+1):
 tab=[value(polys[i],vals) for i in idx]
 for ai in range(na+1):
  pi=total-ai
  if not (0<=pi<=np):continue
  v=(-Mi*Matrix([item.get((ai,pi),0) for item in tab])).applyfunc(cancel)
  for j,c in enumerate(v):
   if c:vals[j][ai,pi]=c
 print('MF888_JET_TOTAL_DONE',total,flush=True)
assert all(not value(polys[i],vals) for i in idx)
print('MF888_D_DRIFT',vals[-1],flush=True)
print('MF888_RECENTERED_C_TABLE',value(polys[8],vals),flush=True)
assert value(polys[8],vals)=={(3,4):-73*U/12,(3,5):-223*U/9}
assert vals[-1][0,1]==U/3
