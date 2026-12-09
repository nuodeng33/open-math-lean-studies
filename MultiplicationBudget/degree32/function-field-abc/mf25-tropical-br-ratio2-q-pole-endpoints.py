from pickle import load,dump
from flint import fmpq,fmpq_mpoly_ctx,ctx
from itertools import combinations
ctx.threads=1
X0,*_=load(open('/tmp/mf25-tropical-br-exceptional-ray-implicit.pkl','rb'))
P,G=load(open('/tmp/mf25-tropical-br-exceptional-ray-two-pivots.pkl','rb'))
K=fmpq_mpoly_ctx.get(('B','U','u','v'));p=(fmpq(-1,6),fmpq(-592,189))
def tr(F,w):
 (a,b),(c,d)=w
 D={(i,j,a*l+c*k,b*l+d*k):v for (i,j,k,l),v in F.items()}
 s=min(e[2]for e in D);t=min(e[3]for e in D)
 return (s,t),K.from_dict({(i,j,k-s,l-t):v for(i,j,k,l),v in D.items()})
def ev(F):
 R={}
 for (i,j,k,l),v in F.to_dict().items():
  if k==0:R[0,0,0,l]=R.get((0,0,0,l),0)+v*p[0]**i*p[1]**j
 return K.from_dict(R)
def fac(F):return [(str(g),m)for g,m in F.factor()[1]]if F else 'zero'
A0={e[:2]+(0,e[3]):c for e,c in P['s0'].items()if e[2]==1}
O={}
for n,w in [('mhalf',((2,1),(-1,0))),('m1',((1,0),(-1,1))),('m2',((1,0),(-2,1)))]:
 print(n,flush=True)
 V={k:tr(F,w)for k,F in [('H19',P['19']),('H18r',G['18']),('H15r',G['15']),('S',P['s0']),('T',X0['guard'][1]),('a',A0)]}
 print('leading values',[(k,fac(ev(F)))for k,(e,F)in V.items()],flush=True)
 d=lambda F:[ev(F.derivative(j))for j in (0,1)]
 M=[d(V[k][1])for k in ('H19','H18r','H15r','S','T')]
 R=[]
 for i,j in list(combinations(range(3),2))+[(3,4)]:
  a,b=M[i];c,d1=M[j];D=a*d1-b*c;R.append(D)
  print('minor',i,j,fac(D),flush=True)
 H=R[0].gcd(R[1]).gcd(R[2]);print('high joint rank loss',fac(H),flush=True)
 O[n]=({k:(e,F.to_dict())for k,(e,F)in V.items()},H.to_dict(),R[-1].to_dict())
dump(O,open('/tmp/mf25-tropical-br-ratio2-q-pole-endpoints.pkl','wb'))
