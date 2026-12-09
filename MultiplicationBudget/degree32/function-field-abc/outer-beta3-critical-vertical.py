from pickle import load
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
ns,R=load(open('/tmp/mf25-beta3-first-unbounded-qfast-pivots.pkl','rb')); K=fmpq_mpoly_ctx.get(ns); a,Fs=R['critical']; G=K.from_dict(a)
P={n:K.from_dict(F) for n,F in Fs.items()}; A,B,C=P[19],P[18],P[15]
i=ns.index('J0')
def coef(F,j):
 return K.from_dict({e[:i]+(0,)+e[i+1:]:v for e,v in F.to_dict().items() if e[i]==j})
T=[coef(F,j) for F in (A,B,C) for j in range(F.degrees()[i]+1)]
from functools import reduce
for Q in T: print('coeff',Q.degrees(),len(Q.to_dict()),flush=True)
assert reduce(lambda a,b:a.gcd(b),T).total_degree()==0
F=T[0]
d=None
for Q in T[1:]:
 E=F.resultant(Q,'b')
 if E:d=E if d is None else d.gcd(E)
 print('r support deg',None if d is None else d.degrees()[1],flush=True)
 if d is not None and d.total_degree()==0:break
print('r factors',[(str(x),i) for x,i in d.factor()[1]],flush=True)
from sympy import Symbol, CRootOf
from sympy.polys.domains import QQ
from sympy.polys.rings import ring
b0,r0=map(Symbol,('b','r')); f=3*r0**3-6*r0**2+9*r0-4
assert d.factor()[1] == [(3*K.gens()[1]**3-6*K.gens()[1]**2+9*K.gens()[1]-4,4)]
rroot=CRootOf(f,0)
FQ=QQ.algebraic_field(rroot); QQb,bb=ring('b',FQ); rr=FQ.from_sympy(rroot)
def spec(H):
 zz={}
 for e,c in H.to_dict().items():
  assert not any(e[2:])
  j,k=map(int,e[:2]); a=(FQ(int(c.numerator))/FQ(int(c.denominator)))*rr**k
  zz[(j,)]=zz.get((j,),FQ.zero)+a
 return QQb.from_dict(zz)
tb=reduce(lambda a,b:a.gcd(b),map(spec,T)).monic()
print('vertical b support deg',tb.degree(),tb.as_expr(),flush=True)
bad=[j for j in range(G.degrees()[i]+1) if spec(coef(G,j))%tb]
print('nonzero guard coefficient remainders',bad,flush=True)
assert not bad
