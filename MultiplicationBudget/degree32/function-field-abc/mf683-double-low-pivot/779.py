import pickle
from functools import reduce
from flint import fmpz_mpoly_ctx
from sympy import QQ, Poly, Symbol, gcd
r,b=Symbol('r'),Symbol('b');C=fmpz_mpoly_ctx.get(('r','b'))
Ps,G,R,F=pickle.load(open('mf778-d0-d1-off-common-resultant.pkl','rb'))
FG=C.from_dict(G)*C.from_dict(F)
RF=Poly.from_dict({(int(i),):int(c) for (i,j),c in R.items()},r,domain=QQ)
for f,m in RF.factor_list()[1]:
 if f.degree()%2==0:continue
 print('odd field r degree',f.degree(),flush=True)
 K=QQ.alg_field_from_poly(f,'rr');z=K.unit
 def cv(D):
  cs={}
  for (i,j),c in D.items(): cs[int(j)]=cs.get(int(j),K.zero)+K.convert(int(c))*z**int(i)
  return Poly.from_dict({(j,):c for j,c in cs.items()},b,domain=K)
 U=reduce(gcd,map(cv,Ps)); V=cv(FG.to_dict())
 print('exact b gcd',U.as_expr(),flush=True)
 while U.degree()>0:
  H=U.gcd(V)
  if H.degree()<=0:break
  U=U.exquo(H)
 print('after excluding chart guards and common curve',U.as_expr(),flush=True)
 assert U.degree()==1 and (U.monic()-Poly.from_dict({(1,):K.one,(0,):2-3*z},b,domain=K)).is_zero
