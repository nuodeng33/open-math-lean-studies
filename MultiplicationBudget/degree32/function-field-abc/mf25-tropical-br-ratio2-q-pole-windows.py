from pickle import load,dump
from flint import fmpq,fmpq_mpoly_ctx,ctx
ctx.threads=1
X,*_=load(open('/tmp/mf25-tropical-br-exceptional-ray-implicit.pkl','rb'))
P,G=load(open('/tmp/mf25-tropical-br-exceptional-ray-two-pivots.pkl','rb'))
K=fmpq_mpoly_ctx.get(('B','U','u','v'));p=(fmpq(-1,6),fmpq(-592,189),0,0)
def tr(F,w):
 (a,b),(c,d)=w # rho=u^a v^b, q=u^c v^d
 D={(i,j,a*l+c*k,b*l+d*k):v for (i,j,k,l),v in F.items()}
 s=min(e[2]for e in D);t=min(e[3]for e in D)
 return (s,t),K.from_dict({(i,j,k-s,l-t):v for(i,j,k,l),v in D.items()})
O={}
for n,w in [('m1-mhalf',((2,1),(-1,-1))),('m2-m1',((1,1),(-2,-1))),('below-m2',((1,0),(-2,-1)))]:
 print(n,flush=True)
 V={k:tr(F,w)for k,F in [('H19',P['19']),('H18r',G['18']),('H15r',G['15']),('S',P['s0']),('T',X['guard'][1])]}
 for k,(e,F) in V.items():print(k,e,'value',F(*p),'normal',[F.derivative(j)(*p)for j in (0,1)],flush=True)
 O[n]={k:(e,F.to_dict())for k,(e,F)in V.items()}
dump(O,open('/tmp/mf25-tropical-br-ratio2-q-pole-windows.pkl','wb'))
