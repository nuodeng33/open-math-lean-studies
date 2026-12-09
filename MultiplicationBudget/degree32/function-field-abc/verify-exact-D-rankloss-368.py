from pathlib import Path
from sympy import Poly,QQ,symbols
import json
b,r=symbols('b r')
data=json.loads(Path('exact-low-matrix-364.json').read_text())
P={n:Poly.from_dict({(i,j):QQ(c) for i,j,c in L},(b,r),domain=QQ) for n,L in data.items()}
guard=P['A']*(P['L']+2*P['A'])
def sat(F):
 while not F.is_zero:
  G=F.gcd(guard)
  if G.total_degree()==0:return F.primitive()[1]
  F=F.exquo(G)
 return F
seq=[sat(P[n]) for n in ('D','Nh','Nk','Nj','Nv')]
F,*Q=seq
G=F
for e in Q:G=G.gcd(e)
print('366 exact determinant and four compatibility numerators',[(a.degree(b),a.degree(r)) for a in seq], 'common curve degree',G.total_degree(),flush=True)
D0=None
for T in Q:
 g=Poly(F.resultant(T).as_expr(),r,domain=QQ)
 if g.is_zero:continue
 D0=g if D0 is None else D0.gcd(g)
 print('366 exact projection degree',D0.degree(),'factors',[(a.degree(),e) for a,e in D0.factor_list()[1]],flush=True)
 if D0.degree()==0:break
from sympy.polys.agca.extensions import FiniteExtension
from sympy.polys.rings import ring
for q,e in D0.factor_list()[1]:
 if q.degree()==61:continue
 U=FiniteExtension(q); R,x=ring('x',U)
 def cv(F):
  C={}
  for (i,j),c in F.terms():C.setdefault(i,{})[(j,)]=c
  return R.from_dict({(i,):U.convert(Poly.from_dict(c,(r,),domain=QQ).rem(q).as_expr()) for i,c in C.items()})
 def gcd(a,b):
  while b:
   g=U.one/b.LC
   while a and a.degree()>=b.degree():
    a-=b*x**(a.degree()-b.degree())*(a.LC*g)
   a,b=b,a
  return a*(U.one/a.LC) if a else a
 T=R.zero
 for E in seq:T=gcd(T,cv(E))
 assert T
 count=T.degree()
 gd=cv(guard)
 if not gd:continue
 while T.degree()>0:
  Z=gcd(T,gd)
  if Z.degree()==0:break
  T,rem=T.div(Z); assert not rem
 assert T.degree()==0
 print('367 exact guard-erased fiber',q.degree(),count,flush=True)
p=10009
r0,b0=1879,-4226
def mod(F):
 return Poly.from_dict({i:int(c.p)*pow(int(c.q),-1,p)%p for i,c in F.terms()},F.gens,modulus=p)
q=next(q.monic() for q,e in D0.factor_list()[1] if q.degree()==61)
Q=mod(q)
assert Q.eval(r0)==0 and Q.diff().eval(r0)!=0
fs=[mod(a).eval(r,r0) for a in seq]
assert fs[0].degree(b)==seq[0].degree(b)
g=fs[0]
for f in fs[1:]:g=g.gcd(f)
assert g.monic()==Poly(b-b0,b,modulus=p)
def s(P0):return mod(P0).eval(r,r0).eval(b,b0)
assert s(guard) and not s(P['D']) and not s(P['S'])
print('367 q61 single chosen good prime',r0,'b',b0,'lc',fs[0].LC(),'guard',s(guard),'rank-three lifted exclusion applies',flush=True)
