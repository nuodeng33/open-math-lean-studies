import pickle
from flint import fmpz_mpoly_ctx
from sympy import QQ,Poly,Symbol
r,b=Symbol('r'),Symbol('b')
C=fmpz_mpoly_ctx.get(('r','b'))
P,A,R=pickle.load(open('mf789-d0-k-slope-zero-projection.pkl','rb'))
factor0=C.from_dict(R).factor()[1]
out=[]
for f,m in factor0:
 d=f.degrees()[0]
 if d%2==0:continue
 rf=Poly.from_dict({(int(i),):int(c) for (i,j),c in f.to_dict().items()},r,domain=QQ)
 K=QQ.alg_field_from_poly(rf,'rr')
 a=K.unit
 def cv(H):
  B={}
  for (i,j),c in H.items():B[int(j)]=B.get(int(j),K.zero)+K.convert(int(c))*a**int(i)
  return Poly.from_dict({(j,):c for j,c in B.items()},b,domain=K)
 B0=cv(P[0]).gcd(cv(P[1])); A0=cv(A)
 while B0.degree()>0:
  U=B0.gcd(A0)
  if U.degree()<=0:break
  B0=B0.exquo(U)
 print('k-slope-zero r degree',d,'guarded b degree',B0.degree(),flush=True)
 if B0.degree()<=0:continue
 fact=B0.factor_list()[1]
 print('b degrees',[(q.degree(),m) for q,m in fact],flush=True)
 out.append((tuple(str(x) for x in rf.all_coeffs()),[(q.degree(),[list(map(str,c.to_list())) for c in q.rep.to_list()]) for q,m in fact]))
assert sorted((len(q)-1, [z[0] for z in b0]) for q,b0 in out)==[(1,[1]),(23,[1])]
with open('mf790-d0-k-slope-zero-odd-fields.pkl','wb') as f:pickle.dump(out,f)
