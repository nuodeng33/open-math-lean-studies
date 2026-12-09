"""Characteristic-zero exclusions certified by an unsaturated good residue gcd."""
from pickle import load,dump
from flint import fmpq_mpoly_ctx,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx,ctx
ctx.threads=1
P,G,M,R=load(open('/tmp/mf25-mixed-degree7-finite-pseudonorm-0.pkl','rb'))
Q=fmpq_mpoly_ctx.get(('b','r'))
fac=Q.from_dict(R).factor()[1]
excluded=[]
for f0,mul in fac:
 fr={int(j):v for (i,j),v in f0.to_dict().items()}
 dr=max(fr)
 good=None
 for p in (65537,65539,65543):
  U=fmpz_mod_poly_ctx(p)
  def conv(x):return int(x.numerator)*pow(int(x.denominator),-1,p)%p
  def u0(v):return U([conv(v.get(j,0)) for j in range(max(v,default=0)+1)])
  try:
   mod0=u0(fr)
   if mod0.degree()!=dr:continue
   for mod,e in mod0.factor()[1]:
    F=fq_default_ctx(modulus=mod.monic(),fq_type='FQ_NMOD')
    B=fq_default_poly_ctx(F)
    def spec(D):
     v={}
     for (i,j),x in D.items():v.setdefault(int(i),{})[int(j)]=x
     return B([F([int(z) for z in (u0(v.get(i,{}))%mod)]) for i in range(max(v,default=0)+1)])
    H=spec(P)
    # P must remain degree seven so its leading coefficient is a local unit.
    if H.degree()!=7:continue
    for c in M.values():
     H=H.gcd(spec(c))
     if H.degree()==0:break
    if H.degree()==0:
     good=p,[int(z) for z in mod],dr
     break
  except ValueError:continue # denominator divisible by p, not a good reduction
  if good:break
 if good:
  excluded.append((f0.to_dict(),good))
  print('exact exclusion by good reduction',dr,mul,good,flush=True)
 else:print('needs exact saturation',dr,mul,flush=True)
dump(excluded,open('/tmp/mf25-mixed-degree7-good-reduction-cert.pkl','wb'))
