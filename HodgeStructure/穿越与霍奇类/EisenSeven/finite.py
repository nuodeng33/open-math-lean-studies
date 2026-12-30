"""Independent modular run on the complete 336-class direct product."""
from integer import rows,z,w,weights,p,q
import numpy as np
from fractions import Fraction
from math import factorial

def calc(root,special,reflect,n,p,X,Y,z,w,cc):
 assert cc==((3-((root-1)//112))%3)*112+(root-1)%112
 def inv(x):
  return pow(int(x),-1,p)
 s=len(z);N=sum(z)
 z=np.array(z,dtype=np.int64)%p;dims=X[:,0]
 U=(X*z%p)*np.array([inv(x) for x in dims])[:,None]%p
 V=(Y.T*dims%p)*inv(N)%p
 assert np.array_equal(U@V%p,np.eye(s,dtype=np.int64))
 h=n+1;un=factorial(n-1)*factorial(n)%p
 I=U[:,0]
 F={(0,0):np.array([[I]+[0*I for i in range(h)]]+[ [0*I for i in range(h+1)] for j in range(h)])}
 L={}
 f=[factorial(i)%p for i in range(2*h+2)]
 fi=[inv(i) for i in f]
 wp=[np.ones_like(w)]
 for k in range(2*h+2):wp.append(wp[-1]*w%p)
 for k in range(1,h+1):
  for b in (0,1):
   a=k-b
   if a>n:continue
   H=np.zeros((h+1,h+1,s),dtype=np.int64)
   for (i,j),Lij in L.items():
    if i>a or j>b:continue
    prev=F.get((a-i,b-j))
    if prev is None:continue
    for m in range(1,k+1):
     for e in range(h-1):H[m,e]+=np.sum(prev[m-1,:e+1]*Lij[e::-1],axis=0)
   for m in range(1,k+1):H[m]=(H[m]%p)*inv(m)%p
   F[a,b]=H
   if k==1:
    C=reflect if not b else special
    unit=sum(U[:,c-1] for c in C)%p
    tmp=w[C[0]-1]
    T=np.array([unit*pow(int(tmp),e,p)%p*fi[e]**2%p for e in range(h+1)])
   else:
    T0=np.zeros((k-1,s),dtype=np.int64)
    for d in range(k-1):
     vec=sum(H[m,m-2-d]*f[m-2] for m in range(d+2,k+1))%p
     T0[d]=V@(vec*fi[d]%p)%p
    if k==h:
     return int(un*int(z[cc])%p*inv(N)%p*sum(int(wp[d][cc])*int(T0[d,cc])*fi[d] for d in range(k-1))%p)
    T=np.zeros((h+1,s),dtype=np.int64)
    for e in range(h+1):
     for d in range(k-1):
      T[e]-=(wp[d+e+1]*T0[d]%p)*(inv(d+e+1)*fi[d]*fi[e]**2%p)
    T=T%p@U.T%p
   L[a,b]=T
   F[a,b][1]=T


def control(P):
 assert all(P%d for d in range(2,1+int(P**0.5))) and P%3==1
 root=next(x for x in range(2,P) if pow(x,3,P)==1)
 def lift(j):
  return np.kron(np.array([[pow(root,(a*b*j)%3,P)for b in range(3)] for a in range(3)],
                           dtype=np.int64),np.array(rows,dtype=np.int64))%P
 X=lift(1);Y=lift(2)
 def mod(x):return x.numerator*pow(x.denominator,-1,P)%P
 wt=np.array([mod(weights(v)) for v in w+p+q],dtype=np.int64)
 x=calc(117,[237],[14],11,P,X,Y,z*3,wt,228)
 y=calc(237,[117],[14],11,P,X,Y,z*3,wt,124)
 print("prime",P,"root B",x,"root C",y,"rational",mod(Fraction(2695,324)),flush=True)
 assert x==y==mod(Fraction(2695,324))
if __name__=="__main__":
 for P in (65521,65497):
  control(P)
