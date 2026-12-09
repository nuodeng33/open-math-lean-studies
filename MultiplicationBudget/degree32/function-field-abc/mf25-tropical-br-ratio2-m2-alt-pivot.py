from pickle import load
from flint import fmpq_mpoly_ctx,fmpq
K=fmpq_mpoly_ctx.get(('B','U','u','v'))
P=(fmpq(-1,6),fmpq(-592,189),0,fmpq(-49,296))
D=load(open('/tmp/mf25-tropical-br-ratio2-q-pole-endpoints.pkl','rb'))['m2'][0]
E=load(open('/tmp/mf25-tropical-br-ratio2-q-pole-end-rank.pkl','rb'))['m2']
A=K.from_dict(D['H18r'][1]);a,b=[A.derivative(i)(*P)for i in (0,1)]
for n,j,V,M in E:
 X=K.from_dict(V);c,d=[X.derivative(i)(*P)for i in (0,1)]
 assert a*d-b*c and not X(*P)
 print('special v=-49/296 exact alternate rank',n,True,flush=True)
