from pickle import load
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
C0,_,_,I,V=load(open('/tmp/mf25-resonance-infinity-q-only-W-quadratic.pkl','rb'))
K=fmpq_mpoly_ctx.get(('b','r','y'))
C=K.from_dict({e[:2]+(0,):v for e,v in C0.items()})
def q(P):
 D={}
 for i,k in ((0,0),(1,1),(3,2)):
  for e,v in P[i].items():D[e[:2]+(k,)]=v if i==1 else v/2
 return K.from_dict(D)
A,B=map(q,V[:2]);D=A.resultant(B,'y')%C
print('quadratic common-direction resultant modulo W:',D.degrees(),len(D.to_dict()),flush=True)
assert A.degrees()[2]==B.degrees()[2]==2
if D:
 print('Generic points force both b-normal and J-normal subleading compared with h',flush=True)
