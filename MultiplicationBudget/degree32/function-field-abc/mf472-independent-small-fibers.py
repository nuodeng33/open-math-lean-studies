from sympy import Poly,symbols
from sympy.polys.agca.extensions import MonogenicFiniteExtension
from math import gcd
from functools import reduce
from pathlib import Path
import json,sys
x=symbols('x');p=23
def trim(a):
 while a and not a[-1]:a.pop()
 return a
def divmod0(a,b,K):
 z=[K.zero]*max(0,len(a)-len(b)+1);a=list(a)
 ib=b[-1].inverse()
 while len(a)>=len(b):
  j=len(a)-len(b);k=a[-1]*ib;z[j]=k
  for i,b0 in enumerate(b):a[i+j]-=k*b0
  trim(a)
 return trim(z),a
def gg(a,b,K):
 while b:a,b=b,divmod0(a,b,K)[1]
 if a:
  c=a[-1].inverse()
  return [x*c for x in a]
 return []
def div0(f,g,K):
 q,r=divmod0(f,g,K);assert not r
 return q
def mul(f,g,K):
 if not f or not g:return []
 q=[K.zero]*(len(f)+len(g)-1)
 for i,v in enumerate(f):
  if v:
   for j,u in enumerate(g):
    if u:q[i+j]+=v*u
 return trim(q)
def rad(f,K,d):
 if len(f)<2:return [K.one]
 w=trim([i*c for i,c in list(enumerate(f))[1:]])
 c=gg(f,w,K);w=div0(f,c,K)
 out=[K.one]
 while len(w)>1:
  y=gg(w,c,K)
  out=mul(out,div0(w,y,K),K)
  w=y;c=div0(c,y,K)
 if len(c)>1:
  assert all(not v for i,v in enumerate(c) if i%p)
  c=[v**(p**(d-1)) for v in c[::p]]
  out=mul(out,rad(c,K,d),K)
 return out
def powm(b,n,m,K):
 z=[K.one]
 while n:
  if n&1:z=divmod0(mul(z,b,K),m,K)[1]
  n//=2
  if n:b=divmod0(mul(b,b,K),m,K)[1]
 return z
def ddf(f,K,d):
 R=[];v=[K.zero,K.one]
 f=rad(f,K,d);z=v
 k=1
 while len(f)>1:
  if len(f)-1<2*k:R.append((len(f)-1,f));break
  z=powm(z,p**d,f,K)
  w=z+[K.zero]*max(0,2-len(z));w[1]-=K.one
  h=gg(f,trim(w),K)
  if len(h)>1:
   assert (len(h)-1)%k==0
   R.append((k,h))
   f=div0(f,h,K)
   if len(f)>1:z=divmod0(z,f,K)[1]
  k+=1
 return R
P=[]
for row in json.loads(Path(sys.argv[1]).read_text()):
 g=reduce(gcd,(int(c) for i,j,c in row))
 D={}
 for i,j,c in row:
  v=(int(c)//g)%p
  if v:D.setdefault(i,{})[j]=v
 P.append([Poly.from_dict(D.get(i,{}),x,modulus=p) for i in range(max(D)+1)])
menu=json.loads(Path(sys.argv[2]).read_text())
out=[]
for d,cs in menu:
 if d>9:continue
 f=Poly.from_list(cs,x,modulus=p)
 K=MonogenicFiniteExtension(f.monic())
 def ev(Z):
  return trim([K.convert(y.rem(f).as_expr()) for y in Z])
 G=[]
 for Z in P:
  G=gg(G,ev(Z),K)
  if len(G)==1: break
 print('472 r deg',d,'fiber deg',len(G)-1,flush=True)
 if not G:
  out.append([d,cs,'whole b line'])
  continue
 H=ddf(G,K,d)
 for e,F in H:
  if e%2:
   out.append([d,cs,e,(len(F)-1)//e,[list(bytes(int(c)%23 for c in v.rep.to_list()[::-1]).rstrip(bytes([0]))) for v in F]])
 print('472 fiber degree menu',[(e,(len(F)-1)//e) for e,F in H],flush=True)
Path(sys.argv[3]).write_text(json.dumps(out,indent=2)+chr(10))
print("472 odd packet degree inventory",[(v[0],v[2],v[3]) if len(v)>3 else v for v in out],flush=True)
