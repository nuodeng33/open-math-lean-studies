from pickle import load
from flint import fmpq, fmpq_mpoly_ctx,ctx
ctx.threads=1
D=load(open('/tmp/mf25-resonance-infinity-b-only-qsmall-resonance.pkl','rb'))
K=fmpq_mpoly_ctx.get(('A','B','u','v'))
V={n:K.from_dict(P) for n,(m,P) in D.items()}
def cf(F,j,k):
 return K.from_dict({e[:j]+(0,)+e[j+1:]:w for e,w in F.to_dict().items() if e[j]==k})
def ev(F,j,a,b):
 d=F.degrees()[j]
 return sum((cf(F,j,k)*(-b)**k*a**(d-k)for k in range(d+1)),K.constant(0))
S,T=V['s0'],V['T']
A,B=cf(S,1,1),cf(S,1,0)
P0=(fmpq(1,24),fmpq(1,128),fmpq(0),fmpq(0))
assert A(*P0)
for n in ['19','18','15']:
 F=V[n]
 E=ev(F,1,A,B)
 print(n,'exact (s0,T) membership',not E%T,flush=True)
 assert E%T==0
G=cf(cf(V['18'],2,0),3,0)
for i in (2,3):
 for n in ('19','15'):
  u=cf(cf(V[n],i,1),5-i,0)
  print('coefficient of',str(K.gens()[i]),'high',n,
  'at center',u(*P0),'normal minor',
   G.derivative(0)(*P0)*u.derivative(1)(*P0)-G.derivative(1)(*P0)*u.derivative(0)(*P0),flush=True)
Rs=[]
for n in ('19','15'):
 F=V[n];det=[]
 for i in (2,3):
  U=cf(cf(F,i,1),5-i,0)
  det.append(G.derivative(0)(*P0)*U.derivative(1)(*P0)-G.derivative(1)(*P0)*U.derivative(0)(*P0))
 Rs.append(-det[1]/det[0])
print('both equal-rate bad pivot ratios',Rs,'coincide?',Rs[0]==Rs[1])
