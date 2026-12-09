"""Exact lifting of the (r,g) support to the rational W normalization."""
from flint import ctx,fmpq_mpoly_ctx,fmpq
from pickle import load,dump
from sys import argv
ctx.threads=1
K=fmpq_mpoly_ctx.get(('z','g'));z,g=K.gens()
r=(1-z**2)*fmpq(1,3)
D=fmpq_mpoly_ctx.get(('r','g'))
for a in argv[1:] or ['k','h']:
 names,W0,G,H,F=load(open(f'/tmp/mf25-resonance-active-Wzero-curve-check-{a}.pkl','rb'))
 poly=D.from_dict({(u[1],u[2]):v for u,v in F.items()})
 output=[]
 for X,m in poly.factor()[1]:
  if X.degrees()[1]==0:continue
  q=K.constant(0)
  rp=[K.constant(1)]
  for i in range(X.degrees()[0]):rp.append(rp[-1]*r)
  for (i,j),c in X.to_dict().items():q+=c*rp[i]*g**j
  fs=q.factor()[1]
  print(a,'lift',X.degrees(),m,'to',[(y.degrees(),e) for y,e in fs],flush=True)
  output.append((X.to_dict(),m,[(y.to_dict(),e) for y,e in fs]))
 dump(output,open(f'/tmp/mf25-resonance-active-Wzero-z-curve-factors-{a}.pkl','wb'))
