"""Exact transverse rank and conormal at the b-linear cancellation curve."""
from pickle import load,dump
from sympy.polys.fields import field
from sympy import QQ,factor
L,r=field('r',QQ)
b=(3*r*r-4*r+1)/(2*r-3)
S=-r/28
P=load(open('/tmp/mf25-supra-mixed-pone-finite-high.pkl','rb'))
def ev_poly(D,db=0):
 A=L.zero
 for (i,j),c in D.items():
  if i>=db:
   A+=L(QQ(int(c.numerator),int(c.denominator)))*(i if db else 1)*b**(i-db)*r**j
 return A
def ev(uv,db=0):
 u,v=uv
 a,c=ev_poly(u),ev_poly(v)
 return a/c if not db else (ev_poly(u,1)*c-a*ev_poly(v,1))/c**2
rows=[]
for n in [17,18,19,23,15]:
 F=P[n]; z=lambda u=0,v=0,k=0,db=0:sum((ev(uv,db)*S**(j-k)*(j if k else 1) for (i,l,j),uv in F.items() if i==u and l==v and j>=k),L.zero)
 assert not z()
 rows.append([z(db=1),z(u=1),z(v=1),z(k=1)])
A=[row+[L(int(i==j)) for j in range(5)] for i,row in enumerate(rows)]
k=0;piv=[]
for j in range(4):
 i=next((i for i in range(k,5) if A[i][j]),None)
 if i is None:continue
 A[k],A[i]=A[i],A[k]
 pivot=A[k][j]; A[k]=[x/pivot for x in A[k]]
 for i in range(5):
  if i!=k and (c:=A[i][j]):A[i]=[u-c*v for u,v in zip(A[i],A[k])]
 piv.append(j);k+=1
print('exact transverse rank',k,'pivots',piv,flush=True)
N=[row[4:] for row in A[k:]]
for n in N:print('exact conormal', [factor(x.as_expr()) for x in n],flush=True)
def conv(x):return (dict(x.numer),dict(x.denom))
dump(([[conv(x) for x in row] for row in rows],[[conv(x) for x in row] for row in N]),
     open('/tmp/mf25-supra-mixed-cancellation-jacobian.pkl','wb'))
