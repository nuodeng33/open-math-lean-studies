import pickle
from functools import reduce
from sympy import QQ, Poly, Symbol, gcd
r,b=Symbol('r'),Symbol('b')
P,G,R=pickle.load(open('projection.pkl','rb'))
assert all(j==0 for i,j in R)
RF=Poly.from_dict({(i,):int(c) for (i,j),c in R.items()},r,domain=QQ)
for f,e in RF.factor_list()[1]:
 print('projected r degree and multiplicity',f.degree(),e,flush=True)
 if not f.degree()%2:continue
 print('odd projected polynomial',f.as_expr(),flush=True)
 K=QQ.alg_field_from_poly(f,'rr')
 z=K.unit
 def cv(D):
  Cs={}
  for (i,j),c in D.items():Cs[int(j)]=Cs.get(int(j),K.zero)+K.convert(int(c))*z**int(i)
  return Poly.from_dict({(j,):c for j,c in Cs.items()},b,domain=K)
 PG=reduce(gcd,map(cv,P))
 print('exact common b gcd',PG.as_expr(),flush=True)
 GG=cv(G)
 assert not PG.is_zero
 while PG.degree()>0:
  H=PG.gcd(GG)
  if H.degree()<=0:break
  print('removed true guard divisor',H.as_expr(),flush=True)
  PG=PG.exquo(H)
 assert PG.degree()==0
 print('remaining b after true guard',PG.as_expr(),flush=True)
 fac=PG.factor_list()[1]
 print('remaining b factor degrees',[h.degree() for h,e1 in fac],flush=True)
 assert all(h.degree()%2==0 for h,e1 in fac)
print('NO_ODD_GUARDED_T17_SLOPE_ZERO',flush=True)
