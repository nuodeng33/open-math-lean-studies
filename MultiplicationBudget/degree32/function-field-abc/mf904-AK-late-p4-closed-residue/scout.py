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

_,fulllo=pickle.load(open('full-late-axis-total-one.pkl','rb'))
from sympy.polys.fields import field
from sympy.polys.domains import QQ
for n in (17,18,15):
 assert Poly(H[n],W).degree()<=1
 H[n]=expand(t*H[n].subs(W,0)+H[n].diff(W))
def eqs(lo):
 return [H[19],H[23],H[18],lo[7],lo[10]-Z*lo[9],H[15]+4*H[17],lo[6],lo[11]-B*H[23],lo[3]+5*B*H[17]]
a,p0,k0,l0,t0,r0,i0,j0,q0,v0,lp=symbols('a p k l tau rho i j qq v late')
sc={A:a,P:a*p0,K:a*k0,L:a*l0,t:a**2*t0,R:a**2*r0,I:a**2*i0,J:a**2*j0,q:a**2*q0,V:a*(v0+U/5)}
frozen={z:0 for n,z in ys.items() if n!=3};frozen.update({F:0,G:0,Z:0,D:2*U/5,K0:0})
geom={x:0 for x in (A,P,K,L,t,R,I,J,q,V)}
weights=(2,1,3,2,2,3,3,2,3)
xs=(k0,v0,t0,i0,j0,l0,r0,q0)
ff,*_=field('U,B',QQ)
def mul(X,Y):
 o={}
 for (i,j),u in X.items():
  for (k,l),v in Y.items():
   if i+k<=4 and j+l<=1:o[i+k,j+l]=o.get((i+k,j+l),ff.zero)+u*v
 return {k:v for k,v in o.items() if v}
def ev(e,vs):
 out={}
 for mon,c in e:
  i,j,*ex=mon
  if i>4 or j>1 or sum(mon)>5:continue
  t={(i,j):ff.from_expr(c)}
  for pw,v in zip(ex,vs):
   for _ in range(pw):t=mul(t,v)
   if not t:break
  for k,x in t.items():out[k]=out.get(k,ff.zero)+x
 return {k:x for k,x in out.items() if x}
for xlate in (ys[4],ys[7]):
 data=[];ers=[]
 for j,(g,h,wgt) in enumerate(zip(eqs(low),eqs(fulllo),weights)):
  pol=Poly(g.subs(frozen,simultaneous=True).subs(sc,simultaneous=True),a)
  assert all(pol.nth(i)==0 for i in range(wgt))
  ext=(h.diff(xlate).subs(frozen,simultaneous=True).subs(geom,simultaneous=True) if wgt==3 else 0)
  ers.append(factor(ext))
  data.append(Poly(pol.nth(wgt)+lp*ext,p0,lp,*xs))
 print('MF904_LATE_AXIS_COLUMNS',xlate,ers,flush=True)
 vals=[{} for _ in xs];terms=[d.terms() for d in data]
 assert all(not ev(t,vals).get((0,0),ff.zero) for t in terms[:8])
 mat=Matrix([[d.coeff_monomial((0,0)+tuple(int(i==j) for i in range(len(xs)))) for j in range(len(xs))] for d in data[:8]])
 inv=mat.inv(method='DM')
 m0=[[ff.from_expr(x) for x in row] for row in inv.tolist()]
 for degree in range(1,6):
  tab=[ev(t,vals) for t in terms[:8]]
  for i in range(5):
   j=degree-i
   if not (0<=j<=1):continue
   rhs=[q.get((i,j),ff.zero) for q in tab]
   for k,row in enumerate(m0):
    val=-sum((x*y for x,y in zip(row,rhs)),ff.zero)
    if val: vals[k][i,j]=val
 assert all(not ev(t,vals) for t in terms[:8])
 out=ev(terms[8],vals)
 print('MF904_RESPONSE',xlate,{k:factor(y.as_expr()) for k,y in out.items() if k[1]},flush=True)
 assert not any(ers) and not any(k[1] for k in out)
