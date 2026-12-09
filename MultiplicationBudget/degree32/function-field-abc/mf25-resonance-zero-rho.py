"""Exact no-first-feedback specialization before q/t elimination."""
from flint import fmpq_mpoly_ctx,ctx
from pickle import load,dump
ctx.threads=1
var,W,D0,hi,D=load(open('/tmp/mf25-resonance-regular-project.pkl','rb'))
j=var.index('rho');V=var+('F',)
Q=fmpq_mpoly_ctx.get(V)
def rd(x):return Q.from_dict({k+(0,):v for k,v in x.items()})
def co(x,k):
 return Q.from_dict({s[:j]+(0,)+s[j+1:]:a for s,a in x.to_dict().items() if s[j]==k})
def sat(f,g):
 while f and (a:=f.gcd(g)).total_degree()>0:f=f//a
 return f
Y={n:rd(x) for n,x in hi.items()}
Y['freezeF']-=Q.gens()[-1]*rd(D)
for n,x in Y.items():
 w=min(k[j] for k in x.to_dict())
 print('rho order',n,w,flush=True)
D1=co(rd(W)*rd(D0),0)
Y0={n:sat(co(x,0),D1) for n,x in Y.items()}
for n,x in Y0.items():
 print('rho0',n,len(x.to_dict()),x.degrees(),flush=True)
 if not x:continue
 fs=x.factor()[1]
 print('factors',n,[(v.degrees(),m,str(v)[:350] if v.total_degree()<=6 else '') for v,m in fs],flush=True)
dump((V,D1.to_dict(),{n:x.to_dict() for n,x in Y0.items()}),open('/tmp/mf25-resonance-zero-rho.pkl','wb'))
