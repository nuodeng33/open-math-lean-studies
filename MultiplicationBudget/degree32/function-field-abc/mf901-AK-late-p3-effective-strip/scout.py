from pathlib import Path
from sympy import symbols,expand,Poly,Matrix,factor,cancel
from math import prod
import sys,pickle
scope=Path(sys.argv[1])
A,R,P,K,I,J,V,D,W,q,L,K0,U,B=symbols('A RR PP KK11 II JJ VV DD WW SS LL KK U B')
t,Z=symbols('t Z')
H,_,_,_,ys=pickle.load(open('mf823-q-falls-high-frozen.pkl','rb'))
_,low=pickle.load(open('full-late-axis-total-three.pkl','rb'))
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
from sympy.polys.fields import field
from sympy.polys.domains import QQ
lpar=symbols('late_input')
ff,*_ = field(','.join(map(str,(A,B,D,U,F,G,Z))),QQ)
pn,ln=2,1
def mul(X,Y):
 out={}
 for (i,j),u in X.items():
  for (k,l),v in Y.items():
   if i+k<=pn and j+l<=ln:
    key=(i+k,j+l);out[key]=out.get(key,ff.zero)+u*v
 return {k:x for k,x in out.items() if x}
def evalonce(terms,vals):
 out={}
 for mon,c0 in terms:
  i,j,*ex=mon
  if i>pn or j>ln or sum(mon)>pn+ln:continue
  c=ff.from_expr(c0)
  if not c:continue
  vec={(i,j):c}
  for d,s in zip(ex,vals):
   for k in range(d):vec=mul(vec,s)
   if not vec:break
  for k,x in vec.items():out[k]=out.get(k,ff.zero)+x
 return {k:x for k,x in out.items() if x}
def solve_ff(M,v):
 m=[r[:]+[x] for r,x in zip(M,v)]
 n=len(m)
 for j in range(n):
  k=next(k for k in range(j,n) if m[k][j])
  m[j],m[k]=m[k],m[j]
  u=m[j][j]
  m[j]=[a/u for a in m[j]]
  for k in range(n):
   if k!=j and (u:=m[k][j]):m[k]=[a-u*b for a,b in zip(m[k],m[j])]
 return [m[i][-1] for i in range(n)]
for chosen in (ys[4],ys[7]):
 fz=dict(late);fz[chosen]=lpar
 change={V:V+A*(3*D-U)}
 pol=[Poly(e.subs(fz,simultaneous=True).subs(change,simultaneous=True),P,lpar,*xs)
      for e in eq+[lo[3]+5*B*H[17]]]
 terms=[z.terms() for z in pol]
 vals=[{} for _ in xs]
 def unit(j): return tuple(0 for _ in (P,lpar)) + tuple(int(i==j) for i in range(len(xs)))
 J=[[ff.from_expr(v.coeff_monomial(unit(i))) for i in range(len(xs))] for v in pol[:8]]
 assert all(not evalonce(e,vals).get((0,0),ff.zero) for e in terms[:8])
 for degree in range(1,4):
  table=[evalonce(e,vals) for e in terms[:8]]
  for i in range(3):
   j=degree-i
   if not(0<=j<=1):continue
   delta=solve_ff(J,[-x.get((i,j),ff.zero) for x in table])
   for k,x in enumerate(delta):
    if x:vals[k][i,j]=x
  print('MF901_TOTAL_DONE',chosen,degree,flush=True)
 assert all(not evalonce(e,vals) for e in terms[:8])
 out=evalonce(terms[8],vals)
 assert not out.get((0,1),ff.zero) and not out.get((1,1),ff.zero)
 for k in ((0,1),(1,1),(2,1)):
  print('MF901_COMPLETE_C',chosen,k,factor(out.get(k,ff.zero).as_expr()),flush=True)
  if k[0]<2: assert not out.get(k,ff.zero)
  if k[0]==2: assert not cancel(out[k].as_expr()/A**3).has(A)
