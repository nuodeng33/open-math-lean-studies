from pickle import load
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
D=load(open('/tmp/mf25-resonance-infinity-b-only-corner-support.pkl','rb'))
K=fmpq_mpoly_ctx.get(('X','Y','Z'));x,y,z=K.gens()
for k,name in [('J-small','strict normal leading'),('q-small','strict normal leading')]:
 print(k,name,flush=True)
 for n in ['19','18','15','s0','P','Q']:
  A=D[k][n]
  maxc=min(e[0] for e in A)
  E=K.from_dict({e[1:]:v for e,v in A.items() if e[0]==maxc})
  print(n,maxc,[(str(g),m) for g,m in E.factor()[1]],flush=True)
