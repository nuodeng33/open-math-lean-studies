from pickle import load,dump
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
_,_,H,_,S,*_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
_,W,_,_=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
_,D,_,_,_=load(open('/tmp/mf25-resonance-square-class-divisor-affine.pkl','rb'))
K=fmpq_mpoly_ctx.get(('b','r','J','q'))
rd=lambda D:K.from_dict({e[:3]+(e[4],):v for e,v in D.items()})
G={**{str(k):rd(H[k])for k in (19,18,15)},'W':rd(W),'D':rd(D),'s0':rd(S)}
O={}
for i,n in enumerate(('b','r','J','q')):
 F={k:K.from_dict({e:c for e,c in P.to_dict().items()if e[i]==0})for k,P in G.items()}
 O[n]={k:P.to_dict()for k,P in F.items()}
 print(n,'size',[(k,len(P.to_dict()),P.degrees() if P else None)for k,P in F.items()],flush=True)
 h=F['19'].gcd(F['18']).gcd(F['15'])
 print(n,'verbatim high gcd',[(str(g)if g.total_degree()<12 else g.degrees(),m)for g,m in h.factor()[1]]if h else 'zero',flush=True)
 for k in ('19','18','15'):
  Z=F[k]
  print(n,k,'factor sizes',[(str(g)if g.total_degree()<6 else g.degrees(),m)for g,m in Z.factor()[1]]if Z else 'zero',flush=True)
dump(O,open('/tmp/mf25-coordinate-zero-strata-scout.pkl','wb'))
