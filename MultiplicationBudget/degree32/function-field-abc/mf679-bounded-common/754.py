import pickle
from math import lcm
from flint import fmpz_mpoly_ctx,fmpq
C=fmpz_mpoly_ctx.get(('r','b','k'));r,b,k=C.gens()
one,zero=C.constant(1),C.constant(0)
with open('mf749-wall-bounded-exact-projection.pkl','rb') as f: PDE,GD=pickle.load(f)
with open('mf750-wall-bounded-k-resultants.pkl','rb') as f: T=[C.from_dict(d) for d in pickle.load(f)]
F=next(ff for ff,e in T[1].factor()[1] if ff.degrees()==(11,6,0))
def info(p):return p.degrees(),p.total_degree(),len(p.to_dict())
def cv(v):
 t={j:fmpq(c) for j,c in v.items()}
 d=lcm(*(int(c.q) for c in t.values()))
 return C.from_dict({j:int(c*d) for j,c in t.items()})
Ys=[cv(z) for z in PDE]; GG=cv(GD)
def coeff(F,i,j):
 return C.from_dict({tuple(0 if u==i else n0 for u,n0 in enumerate(k0)):c for k0,c in F.to_dict().items() if k0[i]==j})
Lf=coeff(F,1,F.degrees()[1])
assert F.degrees()==(11,6,0)
rguards=[Lf]
def strip(q):
 if not q:return q
 ds=q.to_dict(); L={}
 for (i,j,k),c in ds.items():L.setdefault((j,k),{})[(i,0,0)]=c
 gcd0=zero
 for c in L.values():
  gcd0=gcd0.gcd(C.from_dict(c))
 if gcd0.total_degree()>0:
  rguards.append(gcd0)
 return q//gcd0
def red(q):
 while q and q.degrees()[1]>=6:
  b0=q.degrees()[1]
  q=strip(Lf*q-coeff(q,1,b0)*F*b**(b0-6))
 return q
def rem(f,g):
 d=g.degrees()[2];lc=coeff(g,2,d)
 f=red(f)
 while f and f.degrees()[2]>=d:
  z=f.degrees()[2]
  f=red(lc*f-coeff(f,2,z)*g*k**(z-d))
 return f
A=red(Ys[0]); B=[rem(y,A) for y in Ys[1:]]
assert A.degrees()[2]==2 and all(z.degrees()[2]==1 for z in B)
print('on common curve, quadratic low degree',info(A),'k remainders',list(map(info,B)),flush=True)
rguards.append(F.resultant(coeff(A,2,A.degrees()[2]),'b'))
print('on common curve low.leading r-resultants',info(rguards[-1]),flush=True)
if any(x and x.degrees()[2]==0 for x in B):
 for x in B:
  if x and x.degrees()[2]==0:print('constant residual r resultant',info(F.resultant(x,'b')),flush=True)
else:
 from itertools import combinations
 for u,v in combinations(B,2):
  if not u or not v:continue
  gg=red(coeff(u,2,0)*coeff(v,2,1)-coeff(u,2,1)*coeff(v,2,0))
  assert not gg
  print('on common curve linear cross residue',info(gg),flush=True)
 U=next(x for x in B if x)
 for X0 in (A,GG):
  rr=rem(X0,U)
  assert not rr
  print('at common k candidate, low or actual guard residual',info(rr),flush=True)
 rguards.append(F.resultant(coeff(U,2,1),'b'))
 print('on common curve recovery slope r resultant',info(rguards[-1]),flush=True)
print('critical univariate content guard factor degrees',[(u.degrees(),len(u.to_dict())) for u in rguards],flush=True)

F0s={}
for gg in rguards:
 for ff,e in gg.factor()[1]:
  F0s[frozenset(ff.to_dict().items())]=ff
print('univariate r projection source guard degree histogram', sorted(f.degrees()[0] for f in F0s.values()),flush=True)
ODD=[z for z in F0s.values() if z.degrees()[0]%2]
print('odd r guards list',[(z.degrees()[0],str(z) if z.degrees()[0]<=8 else str(z)[:70]) for z in sorted(ODD,key=lambda z:z.degrees()[0])],flush=True)
assert sorted(z.degrees()[0] for z in ODD)==[29,181]
with open('mf754-wall-bounded-common-curve-r-guards.pkl','wb') as f:
 pickle.dump([z.to_dict() for z in ODD],f)
