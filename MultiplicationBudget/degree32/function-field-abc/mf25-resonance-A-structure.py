"""Exact dependency checks on the even frozen coefficient."""
from flint import fmpq_mpoly_ctx,ctx
from pickle import load,dump
ctx.threads=1
var,W,d,hi,D=load(open('/tmp/mf25-resonance-regular-project.pkl','rb'))
B=fmpq_mpoly_ctx.get(var);j=var.index('A')
def co(f,k):
 return B.from_dict({I[:j]+(0,)+I[j+1:]:x for I,x in f.to_dict().items() if I[j]==k})
G={i:B.from_dict(v) for i,v in hi.items()}
G0={i:co(f,0) for i,f in G.items()}
G1={i:co(f,1) for i,f in G.items()}
U=B.gens()[var.index('U')];rho=B.gens()[var.index('rho')]
scale=8*G1['freezeF']-7*U*B.from_dict(D)
print('freeze covariance',bool(not scale),flush=True)
for i,x in G1.items():
 if i=='freezeF':continue
 print('A coeff',i,x.degrees(),[(k,len(y.to_dict()),not x%y) for k,y in G0.items() if k in (17,18,19,23)],flush=True)
X=G1[15]
print('A multiplier relative 17', X//G0[17] if not X%G0[17] else 'not a multiple',flush=True)
