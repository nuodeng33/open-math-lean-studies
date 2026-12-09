from pickle import load,dump
from flint import fmpq,fmpq_mpoly_ctx,ctx
ctx.threads=1
X,*_=load(open('/tmp/mf25-tropical-br-exceptional-ray-implicit.pkl','rb'))
P,G=load(open('/tmp/mf25-tropical-br-exceptional-ray-two-pivots.pkl','rb'))
K=fmpq_mpoly_ctx.get(('B','U','v','u'))
bb=fmpq(-1,6);uu=fmpq(-592,189)
p=(bb,uu,0,0)
def norm(F,d,s):
 D={(i,j,s*k+d*l,l):c for (i,j,k,l),c in F.items()}
 b=min(e[2]for e in D);a=min(e[3]for e in D)
 return (b,a),K.from_dict({(i,j,k-b,l-a):c for (i,j,k,l),c in D.items()})
qSlope={e[:2]+(0,e[3]):c for e,c in P['s0'].items()if e[2]==1}
for label,d,s in [('qzero',1,1),('qpole',2,-1)]:
 O={n:norm(F,d,s)for n,F in [('H19',P['19']),('H18r',G['18']),('S',P['s0']),('T',X['guard'][1]),('a',qSlope)]}
 print(label,flush=True)
 for n,(e,F) in O.items():
  print(n,e,'at center',F(*p),'normal dB,dU',F.derivative(0)(*p),F.derivative(1)(*p),flush=True)
 dump({n:(e,F.to_dict())for n,(e,F)in O.items()},open('/tmp/mf25-tropical-br-inner-q-window-'+label+'.pkl','wb'))
