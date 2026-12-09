"""Use rational W normalization before any exceptional high pivot elimination."""
from flint import ctx,fmpq_mpoly_ctx
from pickle import load,dump
from sys import argv
ctx.threads=1
free=argv[1] if len(argv)>1 else 'k'
old,W0,Wi,D0,V=load(open(f'/tmp/mf25-resonance-active-Wzero-{free}.pkl','rb'))
names=('z','g','s','q','t','tau');K=fmpq_mpoly_ctx.get(names);z,g,s,q,t,tau=K.gens()
r=(1-z*z)/3
bn=z**5-11*z**4+10*z**3-26*z*z+4*z-2
bd=18*(z*z-z+4)
def sat(X,g):
 while X and (h:=X.gcd(g)).total_degree()>0:X=X//h
 return X
rp=[K.constant(1)];bp=[K.constant(1)];dp=[K.constant(1)]
for i in range(max(k[1] for d in [Wi,D0,*V.values()] for k in d)):rp.append(rp[-1]*r)
for i in range(max(k[0] for d in [Wi,D0,*V.values()] for k in d)):bp.append(bp[-1]*bn);dp.append(dp[-1]*bd)
def sub(d):
 n=max(k[0] for k in d);T={}
 for (i,j,*k),v in d.items():
  key=tuple([0]+k)
  T[i,j]=T.get((i,j),K.constant(0))+K.from_dict({key:v})
 Y=K.constant(0)
 for (i,j),u in T.items():Y+=u*bp[i]*dp[n-i]*rp[j]
 return sat(Y,bd)
W,D=sub(Wi),sub(D0)
H={n:sat(sub(x),W*D) for n,x in V.items()}
for i,x in H.items():print(i,x.degrees(),len(x.to_dict()),flush=True)
dump((names,W.to_dict(),D.to_dict(),{n:x.to_dict() for n,x in H.items()}),open(f'/tmp/mf25-Wzero-high-exceptional-z-{free}.pkl','wb'))
