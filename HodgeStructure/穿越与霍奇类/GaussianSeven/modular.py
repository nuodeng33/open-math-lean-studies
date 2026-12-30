"""Independent modular arithmetic implementation of the unscaled recurrence.
Uses the same published character tables as the integer calculation.
"""
from fractions import Fraction
from math import factorial
from inputs import read, CLASSES, TABLES, COEF
import numpy as np

def calc(t,root,special,reflect,n,p=65537):
 assert p==65537 and n<=16
 def mod(s):
  q=Fraction(s);return (q.numerator*pow(q.denominator,-1,p))%p
 def inv(x):
  return pow(int(x),-1,p)
 s=t['nclasses'];N=t['group_order']
 im=next(x for x in range(2,p) if x*x%p==p-1)
 ch=np.array(t['irr'],dtype=np.int64)
 X=(ch[:,:,0]+im*ch[:,:,1])%p;Y=(ch[:,:,0]-im*ch[:,:,1])%p
 z=np.array(t['class_sizes'],dtype=np.int64)%p; dims=X[:,0]
 U=(X*z%p)*np.array([inv(x) for x in dims])[:,None]%p
 V=(Y.T*dims%p)*inv(N)%p
 assert np.array_equal(U@V%p,np.eye(s,dtype=np.int64))
 w=np.array([mod(x) for x in t['rho_a']])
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
     cc=t['inverse_class'][root-1]-1 if 'inverse_class' in t else root-1
     return int(un*int(z[cc])%p*inv(N)%p*sum(int(wp[d][cc])*int(T0[d,cc])*fi[d] for d in range(k-1))%p)
    T=np.zeros((h+1,s),dtype=np.int64)
    for e in range(h+1):
     for d in range(k-1):
      T[e]-=(wp[d+e+1]*T0[d]%p)*(inv(d+e+1)*fi[d]*fi[e]**2%p)
    T=T%p@U.T%p
   L[a,b]=T
   F[a,b][1]=T

def residue(q,p=65537):
 q=Fraction(q)
 return q.numerator*pow(q.denominator,-1,p)%p

def run():
 p=65537
 data=read()
 v=0;control=0
 old=[Fraction(610889423024903295,256),Fraction(3566472467736770865,128),Fraction(1528970792755815045,16)]
 for j,tag in enumerate(TABLES):
  a=data[tag]
  b,c,r=CLASSES[tag]
  t=dict(nclasses=len(a["sizes"]),class_sizes=a["sizes"],group_order=a["group_order"],
         rho_a=a["weights"],irr=a["characters"],inverse_class=[i+1 for i in a["inverse"]])
  x=calc(t,b,[c],[r],13)
  y=calc(t,c,[b],[r],13)
  assert x==y
  v+=residue(COEF[tag])*x
  print(tag,"root B",x,"root C",y,flush=True)
  w=calc(t,b,[b],[r],16)
  print(tag,"#67 control",w,"expected",residue(old[j]),flush=True)
  assert w==residue(old[j])
  control+=residue(COEF[tag])*w
  if tag=="E8":
   u=calc(t,b,[165],[r],10)
   print(tag,"#66 control",u,flush=True)
   assert u==13236
 print("corrected",v%p,"#67 corrected",control%p)
 assert v%p==6963
 assert control%p==397638736144650%p

if __name__=="__main__":
 run()
