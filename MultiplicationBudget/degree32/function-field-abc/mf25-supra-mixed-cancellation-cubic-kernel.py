"""Kernel and R10 derivative at the sole genuine rank-drop cubic."""
from pathlib import Path
from pickle import load
from sympy.polys.fields import field
from sympy import QQ,Poly,Symbol,factor
s=Path(__file__).with_name('mf25-q-pole-low-projection.py').read_text()
exec(s[:s.index('from sympy import groebner')])
L,z=field('r',QQ)
B0=(3*z*z-4*z+1)/(2*z-3)
def cv(uv):
 if hasattr(uv,'numer'):uv=(dict(uv.numer),dict(uv.denom))
 def p(d):return sum(L(QQ(int(c.numerator),int(c.denominator)))*B0**j*z**k for (j,k),c in d.items())
 return L(p(uv[0]))/p(uv[1])
r10=[cv(x) for x in m[1][:5]]
V=[-3*z/56,-z/28,-z*z/56,L(-3)/28,L(-1)/28]
r10b=sum((cv(x.diff(b))*y for x,y in zip(m[1][:5],V)),L.zero)
r10=[r10b,L.zero,L.zero]+r10
cubicvar=Symbol('r')
G=QQ.alg_field_from_poly(Poly(3*cubicvar**3-12*cubicvar*cubicvar+17*cubicvar-6,cubicvar,domain=QQ),alias='r0')
g=G.unit
def ev(y):
 if hasattr(y,'numer'):y=(dict(y.numer),dict(y.denom))
 def p(v):return sum((G.convert(QQ(int(c.numerator),int(c.denominator)))*g**int(k) for (k,),c in v.items()),G.zero)
 return p(y[0])/p(y[1])
mat,_=load(open('/tmp/mf25-supra-mixed-cancellation-full-rank.pkl','rb'))
J=[[ev(z) for z in row] for row in mat]
A=[row[:] for row in J];piv=[];k=0
for j in range(8):
 i=next((i for i in range(k,len(A)) if A[i][j]),None)
 if i is None:continue
 A[k],A[i]=A[i],A[k]
 v=A[k][j];A[k]=[x/v for x in A[k]]
 for i in range(len(A)):
  if i!=k and (v:=A[i][j]):A[i]=[u-v*x for u,x in zip(A[i],A[k])]
 piv.append(j);k+=1
print('exact cubic rank',k,flush=True)
assert len(piv)==7
j0=next(j for j in range(8) if j not in piv)
V=[G.zero]*8;V[j0]=G.one
for i,j in enumerate(piv):V[j]=-A[i][j0]
assert all(not sum((x*y for x,y in zip(row,V)),G.zero) for row in J)
print('kernel b,q,t,a,l,i,u,v:',[G.to_sympy(z) for z in V],flush=True)
print('R10 derivative along kernel:',G.to_sympy(sum((ev(x)*y for x,y in zip(r10,V)),G.zero)),flush=True)
