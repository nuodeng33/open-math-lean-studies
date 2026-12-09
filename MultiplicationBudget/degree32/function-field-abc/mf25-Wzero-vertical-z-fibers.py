"""Exact square class on finite vertical fibers, not only its norm."""
from flint import fmpq_mpoly_ctx,fmpq_poly,ctx
from pickle import load,dump
from sys import argv
ctx.threads=1
r=fmpq_poly([1,0,-1])/3
for t in argv[1:] or ['k','h']:
 names,P,G,Z=load(open(f'/tmp/mf25-Wzero-vertical-qfree-{t}.pkl','rb'))
 K=fmpq_mpoly_ctx.get(names);out=[]
 for i,(_,_,R) in enumerate(Z):
  for f,e in K.from_dict(R).factor()[1]:
   d=f.degrees()[1]
   if d%2==0 or d==3:continue
   co=[0]*(d+1)
   for k,a in f.to_dict().items():assert not any(v for j,v in enumerate(k) if j!=1);co[k[1]]=a
   p=fmpq_poly(co);F=p(r)
   fac=F.factor()[1]
   print(t,i,'r deg',d,'z degrees',[(g.degree(),m) for g,m in fac],flush=True)
   out.append((co,[(list(g),m) for g,m in fac]))
 dump(out,open(f'/tmp/mf25-Wzero-vertical-z-fibers-{t}.pkl','wb'))
