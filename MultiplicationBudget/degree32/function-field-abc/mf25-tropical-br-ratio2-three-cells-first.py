from pickle import load
from flint import fmpq,fmpq_mpoly_ctx,ctx
ctx.threads=1
D=load(open('/tmp/mf25-tropical-br-ratio2-three-cells-local.pkl','rb'))
K=fmpq_mpoly_ctx.get(('L','u','v','w'));L,u,v,w=K.gens()
p=(fmpq(-7,81),0,0,0)
for n,R in D.items():
 F={k:K.from_dict(P)for k,(e,P)in R.items()}
 I=F['H19'];a=I.derivative(0)(*p);assert a
 t=[-I.derivative(j)(*p)/a for j in (1,2,3)]
 print(n,'L first affine correction',t,flush=True)
 for k,T in F.items():
  P=T.derivative(0)(*p)
  X=sum(( (T.derivative(j)(*p)+P*t[j-1])*K.gens()[j]for j in (1,2,3)),K.constant(0))
  print(k,'value unit?',bool(T(*p)),'linear residual factors',[(str(g),m)for g,m in X.factor()[1]]if X else '0',flush=True)
 for k,T in F.items():
  j=3 if n=='less' else 2
  Z=K.from_dict({e:v*fmpq(-7,81)**e[0]for e,v in []}) if False else K.constant(0)
  for e,v in T.to_dict().items():
   if all(e[i]==0 for i in (1,2,3)if i!=j):Z+=v*fmpq(-7,81)**e[0]*K.gens()[j]**e[j]
  print(k,'free-axis after L0',Z,flush=True)
