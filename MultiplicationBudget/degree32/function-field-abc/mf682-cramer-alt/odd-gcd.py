import pickle
from pathlib import Path
from functools import reduce
from flint import fmpz_mpoly_ctx
from sympy import QQ, Poly, Symbol, gcd
r,b=Symbol('r'),Symbol('b')
C=fmpz_mpoly_ctx.get(('r','b'))
for it in (1,0):
 P,G=pickle.loads(Path('mf773-d0-alt-013-t'+str(it)+'.pkl').read_bytes())
 Y=sorted(map(C.from_dict,P),key=lambda s:(s.degrees()[1],s.total_degree()))
 cp=Path('mf775-d0-alt-013-t'+str(it)+'-one-projection.pkl')
 Q=C.from_dict(pickle.loads(cp.read_bytes())[2]) if cp.is_file() else Y[0].resultant(Y[1],'b')
 assert Q and Q.degrees()[1]==0
 F=Q.factor()[1]
 assert sorted((f.total_degree(),e) for f,e in F)==([(2,2),(23,1),(26,1)] if it else [(2,8),(7,2),(23,4),(168,1)])
 print('t pivot',it,'one exact r projection',[(f.total_degree(),e) for f,e in F],flush=True)
 with open('mf775-d0-alt-013-t'+str(it)+'-one-projection.pkl','wb') as f:
  pickle.dump(([y.to_dict() for y in Y],G,Q.to_dict()),f)
 for f,e in F:
  if not f.degrees()[0]%2:continue
  R=Poly.from_dict({(int(i),):int(c) for (i,j),c in f.to_dict().items()},r,domain=QQ)
  K=QQ.alg_field_from_poly(R,'rr')
  Z=K.unit
  n=max(int(i) for y in P+[G] for i,j in y)
  ZS=[K.one]
  for i in range(n):ZS.append(ZS[-1]*Z)
  def cv(D):
   cs={}
   for (i,j),c in D.items():cs[int(j)]=cs.get(int(j),K.zero)+K.convert(int(c))*ZS[int(i)]
   return Poly.from_dict({(j,):c for j,c in cs.items()},b,domain=K)
  U=cv(Y[0].to_dict())
  V=cv(G)
  print('t pivot',it,'r odd degree',R.degree(),'initial b degree',U.degree(),flush=True)
  for yi in Y[1:]:
   U=U.gcd(cv(yi.to_dict()))
   while U.degree()>0:
    D=U.gcd(V)
    if D.degree()<=0:break
    U=U.exquo(D)
   print('actual guarded b running gcd degree',U.degree(),flush=True)
   if U.degree()==0:break
  assert U.degree()==0
print('NO_ODD_FIRST_ALTERNATE_CRAMER',flush=True)
