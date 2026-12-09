from pickle import load
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
X,*_=load(open('/tmp/mf25-tropical-br-exceptional-ray-implicit.pkl','rb'))
K=fmpq_mpoly_ctx.get(('B','U','q','h'))
P={n:K.from_dict(F)for n,(e,F)in X.items()}
S,T=P['s0'],P['guard']
def cf(F,k):return K.from_dict({e[:2]+(0,e[3]):v for e,v in F.to_dict().items()if e[2]==k})
a,b=cf(S,1),cf(S,0)
assert S.degrees()[2]==1 and T.degrees()[2]==0
for n in ('19','18','15'):
 H=P[n];d=H.degrees()[2]
 E=sum((cf(H,i)*(-b)**i*a**(d-i)for i in range(d+1)),K.constant(0))
 assert not E%T
 print(n,'guard elimination exact after weighted normalization',flush=True)
