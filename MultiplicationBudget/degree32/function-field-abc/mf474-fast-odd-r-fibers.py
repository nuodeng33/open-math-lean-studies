from pathlib import Path
import json,sys
from functools import reduce
from math import gcd
from sympy.polys.galoistools import gf_gcdex
from sympy.polys.domains import ZZ
p=23
def tr(a):return bytes(a).rstrip(b'\0')
def conv(a,b):
 if not a or not b:return b''
 # A 32-bit base slot is wider than (22^2)(degree+1) for all inputs here.
 assert min(len(a),len(b))*22**2 < 2**32
 def i(a):
  t=bytearray(4*len(a));t[::4]=a
  return int.from_bytes(t,'little')
 buf=(i(a)*i(b)).to_bytes(4*(len(a)+len(b)-1),'little')
 return tr((buf[j]+3*buf[j+1]+9*buf[j+2]+4*buf[j+3])%23 for j in range(0,len(buf),4))
def sub(a,b):
 n=min(len(a),len(b))
 return tr(b''.join((bytes((x-y)%23 for x,y in zip(a,b)),a[n:],bytes((-z)%23 for z in b[n:]))))
def ps(a,b,c):
 return sub(a,conv(b,bytes([(-c)%23]))) # a + b*c
class F:
 def __init__(self,cs):
  self.f=bytes(cs[::-1]);self.d=len(cs)-1
  assert self.f[-1]==1
  self.dmp=[ZZ(int(v)) for v in cs]
  self.rec=[1]
  self.r=self.f[::-1]
  self.zeros=[]
 def mod(self,a):
  k=len(a)-self.d
  if k<=0:return a
  for j in range(len(self.rec),k):self.rec.append(-sum(self.r[i]*self.rec[j-i] for i in range(1,min(j,self.d)+1))%23)
  z=conv(a[::-1][:k],bytes(self.rec[:k]))[:k]
  q=(z+b'\0'*(k-len(z)))[::-1]
  y=sub(a,conv(q,self.f))
  assert len(y)<=self.d
  return y
 def mul(self,a,b):return self.mod(conv(a,b))
 def inv(self,a):
  assert a
  s,t,g=gf_gcdex([ZZ(int(x)) for x in a[::-1]],self.dmp,23,ZZ)
  assert g==[1]
  return tr(s[::-1])
def trim(x):
 while x and not x[-1]:x.pop()
 return x
def DM(a,b,F):
 a=list(a);ii=F.inv(b[-1]);Q=[b'']*max(0,len(a)-len(b)+1)
 while len(a)>=len(b):
  v=len(a)-len(b);c=F.mul(a[-1],ii);Q[v]=c
  for j,u in enumerate(b[:-1]):
   if u:a[v+j]=sub(a[v+j],F.mul(c,u))
  a.pop();trim(a)
 return trim(Q),a
def GCD(a,b,F):
 while b:a,b=b,DM(a,b,F)[1]
 if not a:return a
 k=F.inv(a[-1])
 return [F.mul(k,z) for z in a]
def MUL(a,b,F):
 out=[b'']*(len(a)+len(b)-1)
 for i,c in enumerate(a):
  for j,e in enumerate(b):
   out[i+j]=sub(out[i+j],F.mul(F.mul(c,e),b'\x16'))
 return trim(out)
def POWM(a,n,h,F):
 b=[b'\1']
 while n:
  if n&1:b=DM(MUL(b,a,F),h,F)[1]
  n//=2
  if n:a=DM(MUL(a,a,F),h,F)[1]
 return b
def DD(h,F):
 assert h
 # Use x^(q^j)-x; it is squarefree regardless of multiplicities of h.
 # Instead of peeling factors, list the odd-degree factors by direct
 # repeated division by each gcd, so early termination remains valid.
 a=[b'',b'\1']; dg=1
 out=[]
 while len(h)>1:
  z=POWM(a,23**F.d,h,F);a=z
  w=z+[b'']*max(0,2-len(z));w[1]=sub(w[1],b'\1')
  U=GCD(h,trim(w),F)
  if len(U)>1:
   assert (len(U)-1)%dg==0
   out.append((dg,U))
   while len(U)>1:
    h,rem=DM(h,U,F);assert not rem
    U=GCD(h,U,F)
   if len(h)>1:a=DM(a,h,F)[1]
  if len(h)-1<=dg: assert len(h)==1
  dg+=1
 return out
P=[]
for row in json.loads(Path(sys.argv[1]).read_text()):
 C=reduce(gcd,(int(c) for i,j,c in row))
 BB=max(i for i,j,c in row);RR=max(j for i,j,c in row)
 T=[bytearray(RR+1) for _ in range(BB+1)]
 for i,j,c in row:T[i][j]=int(c)//C%23
 P.append([tr(z) for z in T])
menu=json.loads(Path(sys.argv[2]).read_text()); out=[]
for d,cs in menu:
 if len(sys.argv)>4 and d<int(sys.argv[4]):continue
 F0=F(cs)
 n=d and F0.mod(F0.f)
 assert not n and F0.mul(b'\2',F0.inv(b'\2'))==b'\1'
 G=[]
 for j in [0,3,4,1,2]:
  T=P[j]
  U=trim([F0.mod(a) for a in T])
  G=GCD(G,U,F0)
  if len(G)==1:break
 print('474',d,cs if d<10 else cs[:5],len(G)-1,flush=True)
 if not G:
  out.append([d,cs,'whole b line'])
 else:
  for v,U in DD(G,F0):
   if v%2:out.append([d,cs,v,(len(U)-1)//v,[list(c) for c in U]])
 Path(sys.argv[3]).write_text(json.dumps(out,indent=2)+chr(10))
print('474 complete',[(v[0],v[2],v[3]) if len(v)>3 else v for v in out],flush=True)
