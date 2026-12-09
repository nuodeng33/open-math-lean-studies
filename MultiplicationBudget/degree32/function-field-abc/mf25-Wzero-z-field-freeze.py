"""Small exact Q(z) or quadratic Q(z,g) coefficient fields for Wzero."""
from flint import fmpq_poly,ctx
from pickle import load,dump
from sys import argv
ctx.threads=1
class Q:
 def __init__(self,n=0,d=1):
  self.n=n if isinstance(n,fmpq_poly) else fmpq_poly([n])
  self.d=d if isinstance(d,fmpq_poly) else fmpq_poly([d])
  assert self.d
  h=self.n.gcd(self.d)
  self.n,self.d=self.n//h,self.d//h
  v=self.d[self.d.degree()]
  self.n,self.d=self.n/v,self.d/v
 def __bool__(x):return bool(x.n)
 def __neg__(x):return Q(-x.n,x.d)
 def __add__(x,y):
  if not x:return y
  if not y:return x
  return Q(x.n*y.d+y.n*x.d,x.d*y.d)
 def __sub__(x,y):return x+-y
 def __mul__(x,y):
  if not x or not y:return Q()
  a=x.n.gcd(y.d);b=y.n.gcd(x.d)
  return Q((x.n//a)*(y.n//b),(x.d//b)*(y.d//a))
 def __truediv__(x,y):
  assert y
  return x*Q(y.d,y.n)
 def data(x):return list(x.n),list(x.d)
 def deg(x):return (x.n.degree(),x.d.degree())
class E:
 def __init__(self,a=None,b=None):self.a=Q() if a is None else a;self.b=Q() if b is None else b
 def __bool__(x):return bool(x.a or x.b)
 def __neg__(x):return E(-x.a,-x.b)
 def __add__(x,y):return E(x.a+y.a,x.b+y.b)
 def __sub__(x,y):return x+-y
 def __mul__(x,y):
  zz=x.b*y.b
  return E(x.a*y.a-zz*c0,x.a*y.b+x.b*y.a-zz*c1)
 def __truediv__(x,y):
  assert y
  if not y.b:return E(x.a/y.a,x.b/y.a)
  Z=E(y.a-y.b*c1,-y.b);norm=(Z*y)
  assert not norm.b and norm.a
  return x*E(Z.a/norm.a,Z.b/norm.a)
 def data(x):return x.a.data(),x.b.data()
 def deg(x):return x.a.deg(),x.b.deg()
def trim(P):
 while P and not P[-1]:P.pop()
 return P
def rem(A,B):
 A=A[:]
 while len(A)>=len(B):
  c=A[-1]/B[-1];j=len(A)-len(B)
  for i,v in enumerate(B):A[i+j]=A[i+j]-c*v
  trim(A)
 return A
def gcd(A,B):
 while B:A,B=B,rem(A,B)
 if A:A=[x/A[-1] for x in A]
 return A
def evalq(P,q):
 y=E()
 for x in P[::-1]:y=y*q+x
 return y
free=argv[1] if len(argv)>1 else 'k'
names,W,G,rows=load(open(f'/tmp/mf25-resonance-active-Wzero-project-{free}.pkl','rb'))
Ls=load(open(f'/tmp/mf25-resonance-active-Wzero-z-curve-factors-{free}.pkl','rb'))
rz=fmpq_poly([1,0,-1])/3
bz=Q(fmpq_poly([-2,4,-26,10,-11,1]),18*fmpq_poly([4,-1,1]))
ZP=[fmpq_poly([1])]
for j in range(max(t[1] for u in rows.values() for t in u)+1):ZP.append(ZP[-1]*rz)
output=[];one=Q(1)
for X,m,F in Ls:
 for tag,(D,mu) in enumerate(F):
  dg=max(g for z,g in D)
  def fg(k):
   t={z:c for (z,g),c in D.items() if g==k}
   return Q(fmpq_poly([t.get(i,0) for i in range(max(t,default=0)+1)]))
  c0,c1=Q(),Q()
  if dg==1:g=E(-fg(0)/fg(1))
  else:
   assert dg==2
   c0,c1=fg(0)/fg(2),fg(1)/fg(2);g=E(Q(),one)
  gp=[E(one)]
  for j in range(5):gp.append(gp[-1]*g)
  def rq(v,T=0):
   grouped={}
   for (b,r,g,s,q,t,tt),a in v.items():
    assert not s and not t
    if tt!=T:continue
    k=(b,g,q);grouped[k]=grouped.get(k,fmpq_poly())+a*ZP[r]
   P=[E() for _ in range(max((k[2] for k in grouped),default=0)+1)]
   for (b,g,q),Z in grouped.items():
    assert b<=1
    P[q]=P[q]+E(Q(Z)*(bz if b else one))*gp[g]
   return trim(P)
  print('starting lift',free,dg,tag,'z degree',max(z for z,g in D),flush=True)
  H=gcd(rq(rows[19]),rq(rows[18]))
  H=gcd(H,rq(rows[15]))
  print('actual same q gcd degree',len(H)-1,flush=True)
  if len(H)==2:
   q= -H[0]
   f0,f1=(evalq(rq(rows['freeze'],i),q) for i in (0,1))
   print('freeze numerators degrees',f0.deg(),f1.deg(),flush=True)
   if f1:
    tau=-f0/f1
    print('tau degrees',tau.deg(),flush=True)
    output.append((D,tag,q.data(),tau.data()))
  dump(output,open(f'/tmp/mf25-Wzero-z-field-freeze-{free}.pkl','wb'))
