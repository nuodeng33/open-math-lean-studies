from pickle import load
from fractions import Fraction as F
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
A=load(open('/tmp/mf25-resonance-infinity-b-only-corner-support.pkl','rb'))['J-small']
Z=fmpq_mpoly_ctx.get(('X','Y','Z')); units=Z.gens()
case=[(F(1,2),F(1,2),F(1,4)),(F(1,2),F(1,4),F(1,4)),(F(1,2),F(1,4),F(1,2)),
 (F(1,2),F(1,4),F(3,4)),(F(0),F(1,2),F(1,2)),(F(0),F(1),F(1,2)),
 (F(0),F(1,2),F(1)),(F(0),F(1,3),F(1)),(F(0),F(1,2),F(1,3)),
 (F(0),F(1,4),F(1,4))]
for k,y,a in case:
 print('k,y,a',k,y,a,flush=True)
 S=[]
 for n in ['19','18','15','W','P','Q','s0']:
  V=A[n];T=min(c+k*u+y*v+a*w for c,u,v,w in V)
  G=Z.from_dict({e[1:]:v for e,v in V.items()if e[0]+k*e[1]+y*e[2]+a*e[3]==T})
  for x in units:
   while not (G%x):G=G//x
  print(n,str(T),[(str(P),d)for P,d in G.factor()[1]],flush=True)
  S.append(T)
 print('tau lower weight (without cancellations)',S[3]+S[4]+S[5]-2*S[6],flush=True)
