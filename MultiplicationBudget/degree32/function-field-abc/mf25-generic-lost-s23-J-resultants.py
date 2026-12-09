from pickle import load,dump
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
ns,D=load(open('/tmp/mf25-generic-lost-s23-scout.pkl','rb'));K=fmpq_mpoly_ctx.get(ns)
out={}
for n,(Y0,P,R,G)in D.items():
 Y=K.from_dict(Y0);L=[K.from_dict(V)for V in R];G=K.from_dict(G)
 res=[]
 for i,V in enumerate(L):
  H=Y.resultant(V,'J0');res.append(H)
  print(n,i,'J resultant',H.degrees(),len(H.to_dict()),flush=True)
 C=res[0].gcd(res[1]);print(n,'plane gcd factors',[(f.degrees(),m)for f,m in C.factor()[1]],flush=True)
 out[n]=([H.to_dict()for H in res],C.to_dict())
 dump(out,open('/tmp/mf25-generic-lost-s23-J-resultants.pkl','wb'))
