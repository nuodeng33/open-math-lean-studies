import pickle
from flint import fmpz_mpoly_ctx,nmod_poly
from sympy import primerange
C=fmpz_mpoly_ctx.get(('r','b','k'))
with open('mf750-wall-bounded-k-resultants.pkl','rb') as f:T=[C.from_dict(d) for d in pickle.load(f)]
F=next(ff for ff,e in T[1].factor()[1] if ff.degrees()==(11,6,0))
assert F.degrees()[2]==0
with open('mf754-wall-bounded-common-curve-r-guards.pkl','rb') as f:OD=pickle.load(f)
for Q0 in OD:
 d=max(u[0] for u in Q0)
 assert all(j==k==0 for i,j,k in Q0)
 cs=[int(Q0.get((k,0,0),0)) for k in range(d+1)]
 if d!=181:continue
 found=False;fcts=set()
 for p in [19]:
  if cs[-1]%p==0:continue
  H=nmod_poly(cs,p)
  for FF,e in H.factor()[1]:
   if FF.degree()!=1 or e!=1:continue
   rho=-int(FF[0])*pow(int(FF[1]),-1,p)%p
   bs=[0]*7
   for (i,j,k),c in F.to_dict().items():bs[j]=(bs[j]+int(c)*pow(rho,i,p))%p
   Y=nmod_poly(bs,p)
   if Y.degree()!=6:continue
   dd=sorted(f.degree() for f,e0 in Y.factor()[1] for _ in range(e0))
   fcts.add(tuple(dd))
   if all(j%2==0 for j in dd):
    print('all b factors even at good place',d,p,rho,dd,flush=True)
    found=True;break
  if found:break
 print('b parity scout',d,found,sorted(fcts),flush=True)
 assert found
