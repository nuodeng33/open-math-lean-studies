from fractions import Fraction as Q
from math import factorial, isqrt

def valid(p):
 for s in range(1,p-1):
  k=((1+pow(s*(s+1),-1,p))*((p+1)//2))%p
  if 0<3*k<p and (2*s+1)%p and not 1<=k*(s+1)%p<k:
   return k,s

def plus(a,b,c=1):
 w=[0]*max(len(a),len(b))
 for j,v in enumerate(a):w[j]+=v
 for j,v in enumerate(b):w[j]+=v*c
 return w
def mul(a,b):
 w=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):w[i+j]+=x*y
 return w
def integ(a,c=0):
 return [c]+[Q(x,i+1) for i,x in enumerate(a)]
def js(n):
 J=[[]]
 for u in range(1,n+1):
  v=[]
  for i in range(1,u):v=plus(v,mul(J[i],J[u-i]),Q(i*(u-i),2))
  J.append(integ(v,Q(1,u*u)))
 return J
def bs(k,J):
 B={}
 for d in range(2,2*k+1):
  for u in range(1,d):
   v=d-u;w=plus([],J[d],-d)
   for i in range(1,u):w=plus(w,mul(J[i],B[u-i,v]),i*(u-i))
   for i in range(1,v):w=plus(w,mul(J[i],B[u,v-i]),i*(v-i))
   B[u,v]=integ(w)
 return B

def poly(k):
 w=[0,1,1]
 for i in range(1,k):
  a=[k-i,k];w=mul(w,mul(a,a))
 return plus([],w,Q(-1,2*k*factorial(k-1)**2))

def two(i,j):
    w=[0,1,1]
    for k in [i,j]:
        for t in range(1,k):
            w=mul(w,[k-t,k])
    return plus([],w,Q(-1,(i+j)*factorial(i-1)*factorial(j-1)))

def primes(bound):
    for p in range(11,bound+1,4):
        if not any(p%i==0 for i in range(3,isqrt(p)+1,2)):
            yield p

def finite(p):
    e=int(p%3==1)
    sset=set(range(1,p-1))
    count=0
    def y(s):
        return ((s+1+pow(s,-1,p))*((p+1)//2))%p
    def step(s):
        return (-1-pow(s,-1,p))%p
    while sset:
        s=min(sset)
        r=step(s)
        t=step(r)
        assert step(t)==s
        sset.difference_update((s,r,t))
        weight=y(s)+y(r)+y(t)
        if r==s:
            assert weight==0
        else:
            assert weight in [p,2*p]
        if weight!=2*p:
            continue
        count+=1
        k,x=min((y(u)+y(step(step(u)))-p,u) for u in (s,r,t))
        assert 0<3*k<p and (2*k-1)*x*(x+1)%p==1
        assert (2*x+1)%p!=0 and k*(x+1)%p>=k
    assert count==(p+1-8*e)//6 and count>0

if __name__=='__main__':
    K=10
    B=bs(K,js(2*K))
    for (i,j),t in B.items():
        assert t==two(i,j)
        if i==j:
            assert t==poly(i)
    print(len(B),"two-point polynomials, total weight <= 20")
    pp=list(primes(1000))
    for p in pp:
        finite(p)
    print(len(pp),"primes 7<p<=1000 with p%4==3, all orbits")
    for p in (23,43):
        k,s=valid(p)
        coefficient=k*k*sum(a*s**i for i,a in enumerate(B[k,k]))
        print("p",p,"k",k,"s",s,"readout",
              coefficient.numerator*pow(coefficient.denominator,-1,p)%p)
