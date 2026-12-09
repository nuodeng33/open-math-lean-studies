from pickle import load
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
ns,G,O=load(open('/tmp/mf25-beta3-first-unbounded-normal-scout.pkl','rb'))
K=fmpq_mpoly_ctx.get(ns); GG=K.from_dict(G)
def c(F,n,i):
 j=ns.index(n)
 return K.from_dict({e[:j]+(0,)+e[j+1:]:a for e,a in F.to_dict().items()if e[j]==i})
def sat(F,G):
 while F and (d:=F.gcd(G)).total_degree()>0:F=F//d
 return F
def sub(F,n,L,M):
 if not F:return F
 d=F.degrees()[ns.index(n)]
 return sum((c(F,n,i)*M**i*L**(d-i)for i in range(d+1)),K.constant(0))
F={n:K.from_dict(P)for n,P in O['critical'].items()}
A,B=c(F[17],'t',1),c(F[17],'t',0);assert A
G1=A*sub(GG,'t',A,-B)
P={n:sat(sub(V,'t',A,-B),G1)for n,V in F.items()if n!=17}
L,M=c(P[23],'s',1),c(P[23],'s',0)
from functools import reduce
from sympy import Symbol,Poly,Rational
from sympy.polys.domains import QQ
from sympy.polys.agca.extensions import FiniteExtension
from sympy.polys.rings import ring
x=Symbol('x')
def fac(F):
 assert F
 return sorted((int(z.degrees()[1]),m) for z,m in F.factor()[1])
E=L.resultant(M,'J0')
assert sorted((f.degrees()[:2],m) for f,m in E.factor()[1])==[((2,5),4),((6,11),1),((8,16),1)]
assert (L.degrees()[2],M.degrees()[2])==(1,2)
U,V=c(L,'J0',1),c(L,'J0',0)
def prem(F,D):
 d=D.degrees()[2]
 while F and (n:=F.degrees()[2])>=d:
  F=c(D,'J0',d)*F-c(F,'J0',n)*K.gens()[2]**(n-d)*D
 return F
for f,m in E.factor()[1]:
 kind=tuple(map(int,f.degrees()[:2]))
 if kind==(2,5):
  assert not U%f and not V%f
  a=c(M,'J0',2)
  assert a%f and not prem(G1,M)%f
  RP=f.resultant(a,'b');base=(f,a)
  assert fac(RP)==[(3,4),(6,2),(25,1)]
 else:
  assert U%f and V%f
  guard=sub(G1,'J0',U,-V)%f
  assert bool(guard)==(kind==(6,11))
  if guard:
   Q={n:sub(P[n],'J0',U,-V) for n in (19,18,15)}
   assert all(F.degrees()[3]==1 for F in Q.values())
   assert Q[19].resultant(Q[18],'s')%f
   ws=[c(Q[n],'s',j)%f for n in (19,18,15) for j in (0,1)]
   res=[f.resultant(W,'b') for W in ws if W]
   R=reduce(lambda x,y:x.gcd(y),res)
   assert fac(R)==[(2,4),(26,1),(36,4),(42,2)]
   print('free s, nonzero J pivot, r support',fac(R),flush=True)
  RP=f.resultant(U,'b').gcd(f.resultant(V,'b'));base=(f,U,V)
  want=[(2,2),(36,1),(42,1)] if kind==(6,11) else [(3,8),(6,4),(25,1),(42,1)]
  assert fac(RP)==want
 print('component',kind,'special r support',fac(RP),flush=True)
 for p,m in RP.factor()[1]:
  deg=int(p.degrees()[1])
  if deg%2==0:continue
  FF=FiniteExtension(Poly({(int(e[1]),):Rational(str(a)) for e,a in p.to_dict().items()},x,domain=QQ).monic())
  Cb,bb=ring('b',FF);rr=FF.generator
  rg=[FF.one]
  for k in range(max(int(F.degrees()[1]) for F in (*base,G1))):
   rg.append(rg[-1]*rr)
  def split(F):
   DD={}
   for e,a in F.to_dict().items():
    assert not any(e[4:])
    j,k,i,u=map(int,e[:4]); D=DD.setdefault((i,u),{})
    D[j,]=D.get((j,),FF.zero)+FF.convert(Rational(str(a)))*rg[k]
   return {k:Cb.from_dict(a) for k,a in DD.items()}
  def gd(a,b):
   while b:
    while a and a.degree()>=b.degree():
     a-=b.mul_term(((int(a.degree()-b.degree()),),a.LC/b.LC))
    a,b=b,a
   return a.mul_ground(FF.one/a.LC) if a else a
  bh=reduce(gd,(split(F).get((0,0),Cb.zero) for F in base))
  assert bh.degree()==(2 if deg==3 else 1)
  assert all(not (w%bh) for w in split(G1).values())
  print('odd special r degree',deg,'b gcd degree',bh.degree(), 'all guard coefficients zero',flush=True)
