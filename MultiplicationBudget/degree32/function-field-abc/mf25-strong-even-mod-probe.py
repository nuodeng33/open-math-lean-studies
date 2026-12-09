from itertools import combinations
from fractions import Fraction as F
from pickle import load
from flint import nmod_mpoly_ctx,nmod_poly,ctx
from sys import argv
ctx.threads=1
data=load(open('/tmp/mf25-strong-even-qt-polys.pkl','rb'))
def profile(d):
 prof={}
 for i,j in d: prof[int(i)]=max(prof.get(int(i),-1),int(j))
 return prof
def maxdeg(a,b):
 u,v=map(profile,(a,b))
 m,n=max(u),max(v)
 Ws={F(0)}
 for P in (u,v):
  Ws|={F(P[i]-P[j],j-i) for i,j in combinations(P,2)}
 return int(min(n*max(j+w*i for i,j in u.items())+m*max(j+w*i for i,j in v.items())-m*n*w for w in Ws))
for p in [65537,65539]:
 C=nmod_mpoly_ctx.get(('b','r'),p)
 pol=[C.from_dict({tuple(map(int,s)):int(c.numerator)*pow(int(c.denominator),-1,p)%p for s,c in f.items()}) for f in data]
 assert [max(profile(f)) for f in data]==[g.degrees()[0] for g in pol]
 G=None
 order=sorted(range(len(pol)),key=lambda j:sum(pol[j].degrees()))
 for i,j in combinations(order,2):
  d=pol[i].resultant(pol[j],'b').to_dict()
  assert all(a==0 for a,b in d)
  if not d:continue
  N=[0]*(int(max(b for a,b in d))+1)
  for (_,k),c in d.items():N[int(k)]=int(c)
  r=nmod_poly(N,p)
  G=r if G is None else G.gcd(r)
  print(p,i,j,'actual',r.degree(),'tropical bound',maxdeg(data[i],data[j]),'gcd',G.degree(),flush=True)
  if G.degree()==0:break
 print(p,'final gcd factor profile',[(f.degree(),m) for f,m in G.factor()[1]],flush=True)
 from pathlib import Path
 Path(f'/tmp/mf25-strong-qt-mod-{p}.txt').write_text(' '.join(map(str,G.coeffs()))+'\n')
