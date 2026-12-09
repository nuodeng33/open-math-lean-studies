from pickle import load,dump
from flint import fmpq,fmpq_mpoly_ctx,ctx
from itertools import combinations
ctx.threads=1
X,*_=load(open('/tmp/mf25-tropical-br-exceptional-ray-implicit.pkl','rb'))
K=fmpq_mpoly_ctx.get(('U','V','u','v'))
# Prior normalized in (B,U,q,h), inject q=V*h/B^2.
D={}
for n,(e,P) in X.items():
 D[n]={(j,k,i-2*k,l+k):v for (i,j,k,l),v in P.items()}
D['qpivot']={(j,0,i,l):v for(i,j,k,l),v in X['s0'][1].items()if k==1}
p=(fmpq(-64,27),fmpq(-2,3),0,0)
def tr(F,A):
 # (B,h) mapped to monomials in (u,v)
 (a,b),(c,d)=A
 T={(i,j,a*k+c*l,b*k+d*l):v for (i,j,k,l),v in F.items()}
 z,x=[min(e[k]for e in T)for k in (2,3)]
 return (z,x),K.from_dict({(i,j,k-z,l-x):v for(i,j,k,l),v in T.items()})
O={}
for n,A in [('pos',((1,0),(1,1))),('neg-small',((-1,0),(3,1))),('neg-mid',((-1,-1),(3,1))),
            ('zero',((0,1),(1,0))),('neg-third',((-1,0),(3,1)))]:
 print(n,flush=True)
 F={k:tr(T,A)for k,T in D.items()}
 ep=n in ('zero','neg-third')
 def E(F):
  if not ep:return K.constant(F(*p))
  R={}
  for (i,j,k,l),v in F.to_dict().items():
   if k==0:R[0,0,0,l]=R.get((0,0,0,l),0)+v*p[0]**i*p[1]**j
  return K.from_dict(R)
 def fac(P):return [(str(g)if g.total_degree()<12 else g.degrees(),m)for g,m in P.factor()[1]]if P else 'zero'
 for k,(e,P) in F.items():print(k,e,'value',fac(E(P)),flush=True)
 S=[(k,[E(F[k][1].derivative(i)) for i in (0,1)])for k in ('19','18','15','s0','guard')]
 for (i,(a,b)),(j,(c,d)) in combinations(S,2):print('normal rank',i,j,fac(a*d-b*c),flush=True)
 O[n]={k:(e,P.to_dict())for k,(e,P)in F.items()}
dump(O,open('/tmp/mf25-tropical-br-Uminus64-groups.pkl','wb'))
