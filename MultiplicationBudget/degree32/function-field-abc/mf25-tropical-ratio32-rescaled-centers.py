from pickle import load,dump
from fractions import Fraction as F
from flint import fmpq_mpoly_ctx,ctx
from itertools import combinations
ctx.threads=1
D=load(open('/tmp/mf25-tropical-ratio32-rescaled-h-chart.pkl','rb'))
K=fmpq_mpoly_ctx.get(('L','M','q'))
def face(P,k):
 D=min(int(t)+int(q)*k for L,M,q,t in P)
 T=K.from_dict({(a,b,c):v for(a,b,c,t),v in P.items()if int(t)+int(c)*k==D})
 q=K.gens()[2]
 while T%q==0:T=T//q
 return T
C={}
for k in map(F,[-2,-1,'-1/2',0,1,2,3]):
 V=[face(D[j][1],k)for j in ('19','18','15','s0')]
 C[str(k)]=[H.to_dict()for H in V]
 if k in (-1,0,2):
  print('boundary',k,'degrees',[H.degrees()for H in V],flush=True)
  continue
 G=K.constant(0)
 for a,b in combinations(V,2):G=G.gcd(a.resultant(b,'M'))
 print('strict',k,'projected L factors',[(str(f),m)for f,m in G.factor()[1]],flush=True)
dump(C,open('/tmp/mf25-tropical-ratio32-rescaled-centers.pkl','wb'))
for k in ('-2','-1/2','0','1','2','3'):
 V=list(map(K.from_dict,C[k]))
 H=V[0]
 print('line analysis',k,flush=True)
 for F,m in H.factor()[1]:
  if F.degrees()[1]!=1:continue
  d=F.to_dict();a=d.get((0,1,0),0);b=d.get((1,0,0),0)*K.gens()[0]+d.get((0,0,0),0)
  def sub(V):
   n=V.degrees()[1]
   return sum((w*K.gens()[0]**i*K.gens()[2]**q*(-b)**j*a**(n-j) for(i,j,q),w in V.to_dict().items()),K.constant(0))
  R=list(map(sub,V[1:]));G=R[0].gcd(R[1]).gcd(R[2])
  print('line',F,'gcd',[(str(F),m)for F,m in G.factor()[1]],flush=True)
