from pickle import load
from flint import fmpq,fmpq_mpoly_ctx,ctx
from fractions import Fraction as F
from itertools import combinations
ctx.threads=1
A=load(open('/tmp/mf25-resonance-infinity-b-only-corner-support.pkl','rb'))['J-small']
K=fmpq_mpoly_ctx.get(('X','Y','Z'));x,Y,Z=K.gens()
def face(n,y,a):
 L=A[n];M=min(c+y*k+a*l for c,j,k,l in L)
 return K.from_dict({e[1:]:v for e,v in L.items()if e[0]+y*e[2]+a*e[3]==M})
def evY(P,v):
 D={}
 for (i,j,k),c in P.to_dict().items():D[i,0,j+k]=D.get((i,0,j+k),0)+c*v**j
 return K.from_dict(D)
def rm(P,x):
 while P and not P%x:P=P//x
 return P
def ff(P):return [(str(f)if f.total_degree()<12 else f.degrees(),m)for f,m in P.factor()[1]]if P else '0'
for d in (F(1,2),F(3,4),F(2)):
 print('equal a,y',d,flush=True)
 S=[rm(evY(face(n,d,d),fmpq(3,4)),Z) for n in ('19','18','15','s0')]
 if d==2:S=[face(n,d,d)for n in ('19','18','15','s0')]
 for z in S:print(ff(z),flush=True)
 U=[a.resultant(b,'Z')if a.degrees()[2]>0 or b.degrees()[2]>0 else a.gcd(b) for a,b in combinations(S[:3]if d<2 else S,2)]
 G=K.constant(0)
 for a in U:G=G.gcd(a)
 print('necessary q support',ff(G),flush=True)
for y,a in [(F(1),F(2)),(F(2),F(1)),(F(1),F(1))]:
 print('unit corner a,y',a,y,flush=True)
 S=[face(n,y,a)for n in ('19','18','15','s0')]
 for z in S:print(ff(z),flush=True)
 G=K.constant(0)
 for u,v in combinations(S,2):
  j='Y'if y==1 else 'Z'
  T=u.resultant(v,j)if u.degrees()[1 if j=='Y' else 2]>0 or v.degrees()[1 if j=='Y'else 2]>0 else u.gcd(v)
  G=G.gcd(T)
 print('necessary projection',ff(G),flush=True)
