"""Exact upper-set check for two Kummer packages before the surface integrals."""
if not __debug__: raise RuntimeError("run without -O")

from fractions import Fraction as F
import itertools as it
S=list(it.product([1,-1],repeat=4))
def mm(A,B):return tuple(tuple(sum(a*b for a,b in zip(r,c)) for c in zip(*B))for r in A)
def tr(A):return tuple(zip(*A))
def add(A,a,B,b):return tuple(tuple((a*x+b*y)for x,y in zip(r,s))for r,s in zip(A,B))
Iv=tuple(tuple(int(i==j)for j in range(4))for i in range(4))
J=((0,0,-1,1),(0,0,1,1),(1,-1,0,0),(-1,-1,0,0))
N=((0,0,1,1),(0,0,1,-1),(1,1,0,0),(1,-1,0,0))
La=((-1,1,0,0),(1,1,0,0),(0,0,-1,1),(0,0,1,1))
def g(k,t):
 a,b=k.numerator,k.denominator;v,w=t.numerator,t.denominator
 return mm(add(Iv,b*b-2*a*a,J,2*a*b),add(Iv,w*w+2*v*v,N,2*v*w)),(b*b+2*a*a)*(w*w-2*v*v)
def det4(M):
 (a,b,c,d),(e,f,g,h),(i,j,k,l),(m,n,o,p)=M
 return ((a*f-b*e)*(k*p-l*o)-(a*g-c*e)*(j*p-l*n)+(a*h-d*e)*(j*o-k*n)
 +(b*g-c*f)*(i*p-l*m)-(b*h-d*f)*(i*o-k*m)+(c*h-d*g)*(i*n-j*m))
def rows(s,t):
 return ((1,-s,0,0),(1,0,0,0)if s==1 else(0,1,0,0),(0,0,1,-t),(0,0,1,0)if t==1 else(0,0,0,1))
def weights(V):
 (a,k),(b,l)=V
 T=[];R=[]
 for s,t,q,v in S:
  Q=tuple(tuple(l*x for x in row)for row in mm(rows(s,t),tr(a)))+tuple(tuple(k*x for x in row)for row in mm(rows(-q,-v),tr(b)))
  W=mm(Q,La)
  r=j=0
  for L in it.combinations(range(8),4):
    H=[Q[i]for i in L]; d=det4(H)
    if not d:continue
    dm=sum(det4([Q[y]if y!=x else W[y]for y in L])for x in L if x<4)
    w=4**sum(i%2 for i in L)
    r+=w*d**4;j+=w*d**3*dm
  T.append(j); R.append(r)
 return R,T
def cuts():
 out=[]
 for k in range(1,2**16-1):
    L=[i for i in range(16)if k>>i&1]
    if all(((i&(i^j))==0)==False or (k>>j)&1 for i in L for j in range(16)):
       out.append(L)
 return out
C=cuts()
def test(V,show=False):
 R,T=weights(V)
 Z1=[-(s[0]+s[1])*r for s,r in zip(S,R)]
 Z2=[-(s[2]+s[3])*r for s,r in zip(S,R)]
 assert sum(T)==sum(Z1)==sum(Z2)==0
 if show:
   for s,t,z1,z2,r in zip(S,T,Z1,Z2,R):print(s,t,z1,z2,r)
 def check(T):
    d=[sum(T[i]for i in L)for L in C]
    return (min(d),sum(x<0 for x in d),sum(x==0 for x in d))
 a=check(T);b=check(Z1);c=check(Z2)
 return (a[1:],b[1:],c[1:]),a[0]>0 and b[0]>=0 and c[0]>=0

if __name__ == '__main__':
 V=[(k,t)for k in [F(0),F(1,3),F(-1,3),F(1,7),F(-1,7)]for t in [F(0),F(1,7),F(-1,7),F(1,8),F(-1,8),F(1,14),F(-1,14),F(1,19),F(-1,19)]]
 assert len(C)==166
 print("angles",len(V))
 for i,v in enumerate(V):
   for u in V:
     k,h=test([g(*v),g(*u)])
     if not h or any(x!=(0,0) for x in k):
         raise ArithmeticError((u,v,k))
 print('all strict')
