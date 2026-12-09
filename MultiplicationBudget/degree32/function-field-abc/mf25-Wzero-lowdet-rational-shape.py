"""Compute the lost completed-low determinant on the W conic."""
from flint import fmpq_mpoly_ctx,fmpq_poly,ctx
from pickle import load,dump
ctx.threads=1
K=fmpq_mpoly_ctx.get(('z','g'));z,g=K.gens()
r=(1-z*z)/3
bn=z**5-11*z**4+10*z**3-26*z*z+4*z-2
bd=18*(z*z-z+4)
def sub(d):
 n=max(k[0] for k in d)
 u=K.constant(0)
 rp=[K.constant(1)]
 for j in range(max(k[1] for k in d)):rp.append(rp[-1]*r)
 bp=[K.constant(1)];dp=[K.constant(1)]
 for j in range(n):bp.append(bp[-1]*bn);dp.append(dp[-1]*bd)
 for (i,j,k,s,q,t,T),v in d.items():
  assert not any((s,q,t,T))
  u+=v*dp[n-i]*bp[i]*rp[j]*g**k
 return u
for m in 'kh':
 ns,W0,W,D,rows=load(open(f'/tmp/mf25-resonance-active-Wzero-{m}.pkl','rb'))
 a,od=sub(D),sub(W)
 print(m,'odd pivot factored',[(x.degrees(),e) for x,e in od.factor()[1]],flush=True)
 L=[]
 for x,e in a.factor()[1]:
  if x.gcd(od*bd).total_degree()>0:continue
  print(m,'D factor away from guards',x.degrees(),e,str(x) if x.total_degree()<10 else '',flush=True)
  if x.degrees()[1]:L.append((x.to_dict(),e))
 dump(L,open(f'/tmp/mf25-Wzero-lowdet-rational-shape-{m}.pkl','wb'))
