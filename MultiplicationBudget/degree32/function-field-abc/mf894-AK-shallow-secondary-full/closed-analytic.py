from pathlib import Path
from sympy import symbols,expand,Poly,Matrix,factor,cancel
from math import prod
import sys,pickle
scope=Path(sys.argv[1])
A,R,P,K,I,J,V,D,W,q,L,K0,U,B=symbols('A RR PP KK11 II JJ VV DD WW SS LL KK U B')
t,Z=symbols('t Z')
H,_,_,_,ys=pickle.load(open('mf823-q-falls-high-frozen.pkl','rb'))
_,low=pickle.load(open('full-p-weight-five.pkl','rb'))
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
from sympy import Rational
eqs.append(('H17',H[17]))
weights=[2,1,3,2,2,3,3,2,3,3]; pweights=[1,1,2,1,1,2,1,1,0,2]
frozen={F:0,G:0,Z:0}
d0=symbols('angular'); dx=2*U/5+d0
xs=[k0,v0,t0,i0,j0,l0,r0,q0,d0]
extra={k0:p0*(k0+U/5),v0:3*dx-U+p0*(v0-3*U/5),
       t0:p0**2*t0,i0:p0*(i0+3),j0:p0*j0,l0:p0**2*(l0-1),r0:p0*r0,q0:p0*q0,D:dx}
np=3
polys=[]
for (name,eq),w,pw in zip(eqs,weights,pweights):
 pol=Poly(eq.subs(frozen,simultaneous=True).subs(sub,simultaneous=True),a)
 assert all(pol.nth(i)==0 for i in range(w)),name
 q=expand(sum(pol.nth(i)*a**(i-w) for i in range(w,pol.degree()+1)))
 n=Poly(q.subs(extra,simultaneous=True),p0,*xs)
 assert all(not c or mon[0]>=pw for mon,c in n.terms()),name
 polys.append([((mon[0]-pw,*mon[1:]),c) for mon,c in n.terms() if c and sum(mon)-pw<=np])
 print('MF893_ROW',name,len(polys[-1]),flush=True)

def mul(X,Y):
 out={}
 for i,u in X.items():
  for j,v in Y.items():
   if i+j<=np:out[i+j]=out.get(i+j,0)+u*v
 return out

def value(e,vals):
 out={}
 for mon,c in e:
  if mon[0]>np:continue
  term={mon[0]:c}
  for deg,W in zip(mon[1:],vals):
   for _ in range(deg):
    term=mul(term,W)
    if not term:break
   if not term:break
  for k,x in term.items():out[k]=out.get(k,0)+x
 return {k:cancel(x) for k,x in out.items() if cancel(x)}

idx=[0,1,2,3,4,5,6,7,9]
vals=[{} for _ in xs]
base=[value(polys[i],vals).get(0,0) for i in idx]
print('MF893_EXACT_ALL_A_BASE',base,flush=True)
assert all(z==0 for z in base)
M=Matrix([[sum(c for mon,c in polys[i] if mon[0]==0 and mon[j+1]==1 and sum(mon)==1)
           for j in range(len(xs))] for i in idx])
print('MF893_PIVOT_ALL_A',factor(M.det()),flush=True)
Mi=M.inv(method='DM')
for k in range(1,np+1):
 tab=[value(polys[i],vals) for i in idx]
 v=(-Mi*Matrix([x.get(k,0) for x in tab])).applyfunc(cancel)
 for j,co in enumerate(v):
  if co:vals[j][k]=co
 print('MF893_P_DONE',k,flush=True)
assert all(not value(polys[i],vals) for i in idx)
print('MF893_ALL_A_C_P_THROUGH3',value(polys[8],vals),flush=True)
assert value(polys[8],vals)=={}
