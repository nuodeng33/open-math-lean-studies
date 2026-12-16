"""L20a. Low-index row shifts from the common mixture, q >= 4.
The integer engine adapts check_U63.py.
Run python3 -BI check_l20a.py with SymPy and NumPy. All polynomial
coefficients are arbitrary precision rational numbers or integers.
"""
if not __debug__:raise RuntimeError("Assertions required.")

from math import comb,lcm
from sympy.polys.rings import ring
from sympy.polys.domains import QQ
import numpy as np
R,t,y,A,B,U,M=ring('t,y,A,B,U,M',QQ)
one=R.one
def conv(p,q):
 out=[R.zero]*(len(p)+len(q)-1)
 for i,f in enumerate(p):
  for j,g in enumerate(q):out[i+j]+=f*g
 return out
def quot(p,a):
 h=[p[-1]]
 for q in p[-2::-1]: h.append(q+a*h[-1])
 assert not h[-1];return h[-2::-1]
def jet(h,w):
 v=sum([f*w**i for i,f in enumerate(h)])
 d=sum([i*f*w**(i-1) for i,f in enumerate(h) if i>0])
 return v,d
def diff(h,g,s):
 u,v=jet(h,s);a,b=jet(g,s)
 return 2*u*a,(a*v-u*b).exquo(s),a
def temp(n,d,shift):
 r=t*t
 f,p,j=diff(n,d,one)
 ft,l,h=diff(n,d,t)
 a=h*h*(1+t)**3; b=j*j*(1+t)**3; f*=a; p*=a; ft*=b; l*=b
 T=2*j*j*a
 q=(2*(f-ft)-(1-r)*(p+l)).exquo((1-r)**3)
 X=(l-p).exquo(2*(1-r))+(1+r+2*shift)*q*QQ(1,2)
 Y=-p-q*(r+shift)**2-2*X
 E=-f-X-Y+q*(r+shift)**2*(1+shift)
 part=conv([E,R.zero,Y,R.zero,X],d)
 for i,v in enumerate(n):part[i]+=T*v
 full=conv(part,[shift,R.zero,one])
 for i,v in enumerate(d):full[i]-=q*(1+shift)**2*(r+shift)**2*v
 P=quot(quot(quot(quot(full,one),one),t),t)
 return [q],P,[T],[i*T for i in d]
def template(a):
 d=[y**4,A*y**3,B*y**2,A*y,one]
 n=[R.zero]*4+[one]
 return temp(n,d,a)
q,P,T0,H=template(M)
from fractions import Fraction as F
from functools import lru_cache
@lru_cache(None)
def matr(n,l,h):
 den=lcm(l.denominator,h.denominator)
 L,H=int(l*den),int(h*den)
 return np.array([[den**(n-i)*sum(comb(i,b)*L**(i-b)*H**b*comb(n-i,k-b) for b in range(max(0,k-n+i),min(k,i)+1)) for i in range(n+1)]for k in range(n+1)],dtype=object)
def tr(t,m,a):
 return np.moveaxis(np.tensordot(t,np.moveaxis(m,a,0),axes=([1],[0])),0,a)
def power(m,l,h,k):return tr(matr(m.shape[k]-1,l,h),m,k)

import time
# Power residual indices t->X, j->Y, A->A, B->B, z->M
def prep():
 # Keep overhead low by expanding only the two universal linear replacements. 
 z=M
 A0=B+QQ(809,500)-A;B0=2-(B+QQ(809,500))*A
 raw=[]
 for row in [q,P]:
  k=R.zero
  for i,g in enumerate(row):k+=g.compose({A:A0,B:B0,M:U})*z**i
  assert all(e[4] in (0,1) for e in k)
  raw.append((k.compose({U:R.zero}),k.diff(U)))
 return raw
raw=prep()
start=time.time()
def case(I):
 if I==1:
  # X=t/y, Y=y
  t0=t*y; j=one*QQ(27,25); h=y
  num=13*one;den=20*one
  c=(j**4-1)*(j**4-t0**4)
  b=y**4*(1-y**4)*(1-t**4)
  N=F(1)
 else:
  t0=t;h=y
  if I==2:
   j=one*QQ(26,25);num=49*one;den=100*one
  else:
   assert I==3
   j=one*QQ(41,40);num=9*one;den=20*one
  c=(j**4-1)*(j**4-t**4)
  b=(1-y**4)*(y**4-t**4)
  N=F(2,5) if I==2 else F(9,20)
 return t0,j,h,num,den,c,b,N
# Encoded exponents for X,Y,chi0,U,z. Checked for no carry at every multiplication.
def enc(i,j,a,b,z):
 assert 0<=i<256 and 0<=j<256 and 0<=a<16 and 0<=b<16 and 0<=z<32
 return i+(j<<8)+(a<<16)+(b<<20)+(z<<24)
def dec(e):return e&255,(e>>8)&255,(e>>16)&15,(e>>20)&15,e>>24
def rawz(p):
 assert all(e[4]==0 for e in p)

 D=lcm(*(int(c.denominator) for c in p.values()))
 return {enc(i,j,a,b,k):int(c*D) for (i,j,a,b,u,k),c in p.items()},D
def add(*parts):
 r={}
 T=lcm(*(d for v,d in parts))
 for v,d in parts:
  g=T//d
  for k,b in v.items():r[k]=r.get(k,0)+b*g
 return {k:b for k,b in r.items() if b},T
def mul(poly,*fac):
 r,d=poly
 lim=[max(e) for e in zip(*map(dec,r))]
 for f in fac:
  p,q=rawz(f)
  lim=[a+max(b) for a,b in zip(lim,zip(*map(dec,p)))]
  enc(*lim)
  d*=q
  c={}
  for j,b in p.items():
   for i,a in r.items():c[j+i]=c.get(j+i,0)+b*a
  r=c
 return r,d
def scaled(i,T,j,f):
 cf=[g.compose({t:T,y:j}) for g in raw[i]]
 if not i:return rawz(cf[0])
 return add(*[mul(rawz(g),m) for g,m in zip(cf,f)])
def timesden(v,T,h,i):
 for x in (one,one,T,T,*([M] if i else [])):
  v=mul(v,x*x+h*h-A*h*x,x*x+h*h+(QQ(809,500)+B)*h*x)
 return v

def mixed(I,i,k):
 T,j,h,num,den,c,b,N=case(I)
 f=scaled(i,T,j,[den,num])
 if k:
  g=scaled(i,T,h,[den,num])
  f=add(mul(timesden(f,T,h,i),c),mul(timesden(g,T,j,i),b))
 return f[0],N
def transform(m,h,a):
 n=m.shape[a]-1
 if n<20:return power(m,0,h,a)
 # projection x -> h*v/(1+v), upper endpoint positive
 # Scale, then add successively longer prefixes, an exact binomial transform.
 x=np.moveaxis(m,a,0)
 for i in range(n+1):
  x[i]*=h.numerator**i*h.denominator**(n-i)
 for i in range(1,n+1):x[1:i+1]+=x[:i]
 return m
@lru_cache(None)
def smat(n,i):
 if i==0:
  return np.array([[comb(n-k,j-k)*2**(n-j) if j>=k else 0 for k in range(n+1)] for j in range(n+1)],dtype=object)
 return np.array([[comb(k,j)*2**j if j<=k else 0 for k in range(n+1)] for j in range(n+1)],dtype=object)
def subdiv(m,axes,powers=3):
 if powers:
  old=m
  for ii in range(powers):
   m=np.zeros((*old.shape[:-1],old.shape[-1]+1),dtype=object)
   m[...,:-1]=old;m[...,1:]+=old;old=m
 def solve(a,ls):
  neg=np.where(a<0)
  if not len(neg[0]):return 1
  assert ls, 'more subdivision needed'
  ax=ls[0]
  aa=a[tuple(slice(None) if i in ls else slice(min(x),max(x)+1) for i,x in enumerate(neg))]
  return sum(solve(tr(smat(a.shape[ax]-1,i),aa,ax),ls[1:]) for i in (0,1))
 return solve(m,axes)

def triangle(m,lower):
 # y = 1-(1-t)Y, Y in [0,1]; t in [lower,1].
 n=m.shape[1]-1
 d=np.array([[comb(i,j)*(-1)**j if i>=j else 0 for i in range(n+1)] for j in range(n+1)],dtype=object)
 m=tr(d,m,1)
 p=np.zeros((m.shape[0]+n,*m.shape[1:]),dtype=object)
 for j in range(n+1):
  for h in range(j+1):p[h:m.shape[0]+h,j]+=m[:,j]*comb(j,h)*(-1)**h
 return power(transform(p,F(1),1),lower,F(1),0)
def check(I,i,k,mode=0):
 e,N=mixed(I,i,k)
 total=0
 rises=[]
 l=[{} for _ in range(10)]
 for key,v in e.items():
  x,y,a,u,z=dec(key)
  
  if mode==1:
   y+=z
  elif mode==2:
   z+=y
  l[u][(x,y,a,z)]=v
 del e
 assert l[0]
 for u in range(len(l)):
  if not l[u]:continue
  vals=l[u];l[u]=None;lo=np.array(list(vals.keys())).min(0)
  hi=np.array(list(vals.keys())).max(0)
  lo[2]=0
  if mode!=2:lo[3]=0
  sh=hi-lo+1
  m=np.zeros(sh,dtype=object)
  xx,yy=map(int,lo[:2])
  for (x,y,a,z),v in vals.items():m[x-xx,y-yy,a,z-lo[3]]=v
  m=transform(m,F(619,1000),2)
  if I==1:
   m=transform(transform(m,F(1),1),F(1),0)
  else:m=triangle(m,N)
  if mode in (1,2):m=transform(m,F(1),3)
  if mode==3:m=tr(np.array([[comb(i,j) if j<=i else 0 for i in range(sh[3])] for j in range(sh[3])],dtype=object),m,3)
  if not k and not u:
   # pure pole: a positive term even at every endpoint except t=0,1
   assert m[...,0].min()>=0 and m[...,0].max()>0
   if I!=1:assert m[0,...,0].max()>0
  rises.append(subdiv(m,[3,1,0]*8))
  total+=m.size
  del m
 print(I,i,k,mode,total,rises,'PASS',round(time.time()-start,2),flush=True)
 return total
if __name__=='__main__':
 total=0
 for I in (1,2,3):
  for i in (0,1):
   for k in (0,1):
    for mode in ([1,2,3] if I==1 and k and i else [0]):total+=check(I,i,k,mode)
 print('L20a PASS',total)
