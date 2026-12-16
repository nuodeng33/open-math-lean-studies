"""R17: exact integer certificate; python3 -IB check_r17.py (SymPy)."""
assert __debug__
from sympy.polys.rings import ring
from sympy import ZZ
from math import comb
R,v,c=ring("v,c",ZZ)
P=1+v+v**2
O,d1,d2=1+c*v**5,1+c*v**3,1+c*v
g=5-6*v**3-3*v**4-6*v**5
f=6+3*v+6*v**2-5*v**5
B=g-c*f
u=(1+v)**3*(c*v**5+6*c*v**3+3*c*v+3*v**4+6*v**2+1)
m=c*v**5+3*c*v**4+6*c*v**3+6*v**2+3*v+1
J=4*c*v**5+12*c*v**4+9*c*v**3-3*c*v**2-9*c*v-3*c-3*v**5-9*v**4-3*v**3+9*v**2+12*v+4
L=3*P*(1-v)*(1-c)
Q=[L,2*(1+v)*L,J,2*(1+v)*m,v*m]
k=8+v
T=[k-13,(k-13)*(1+v),k*P-13*v,k*(1+v)*(1+v**2)]
A=B**2*(d1**2+d2*O)*d2
N=u*A*O
D=5*13**2*P*(1-v)*(1-c)*d1**4*u-v**2*(1+c)*(1+v)**2*k**2*A
H=[R.zero]*9
for i,x in enumerate(Q):
 h=x*D*(1+v**2)**2
 H[i]+=h*d2
 H[i+4]+=h*O
for i,x in enumerate(T):
 for j,y in enumerate(T):H[i+j]-=2*d2*N*x*y
def proof(label,polys,aa=19,bb=25):
 d=max(p.degree(c) for p in polys);n=max(p.degree(v) for p in polys)
 E=[g**j*f**(d-j) for j in range(d+1)]
 def transf(p):
  a=sum(t*v**i*E[j]*c**j for (i,j),t in p.items())
  y=[[0]*(n+5*d+1) for _ in range(d+1)]
  for (i,j),t in a.items():
   y[j][i]=int(t)*aa**i*bb**(n+5*d-i)
  for t in y:
   for i in range(1,len(t)):
    for k in range(i,0,-1):t[k]+=t[k-1]
  return [sum(comb(d-j,s-j)*y[j][i] for j in range(s+1)) for i in range(n+5*d+1) for s in range(d+1)]
 a=list(zip(*(transf(p) for p in polys)))
 N=len(polys)-1
 def box(u,k,w,m):
  coeff=[]
  for i in range(N+1):
   coeff.append([sum(comb(j,l)*comb(N-j,i-l)*u**(j-l)*k**(N-j-i+l)*w**l*m**(i-l) for l in range(max(0,i-N+j),min(j,i)+1)) for j in range(N+1)])
  zero=0
  for p in a:
   for j,h in enumerate(coeff):
    q=sum(s*t for s,t in zip(p,h))
    assert q>=0
    zero+=not q
  assert zero<len(a)*(N+1)
  print(label,u,k,w,m,'degrees',n,d,'all',len(a)*(N+1),'zeros',zero)
 if N==0:box(0,1,1,0);return
 for A,B in zip([(0,1),(23,10)],[(23,10),(1,0)]):box(*A,*B)
proof("D",[D])
proof("H",H)

