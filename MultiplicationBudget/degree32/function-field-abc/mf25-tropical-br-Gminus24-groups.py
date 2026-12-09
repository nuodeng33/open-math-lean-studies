from pickle import load,dump
from flint import fmpq,fmpq_mpoly_ctx,ctx
from itertools import combinations
ctx.threads=1
_,_,H,_,s0,*_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
_,W,_,_=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
_,DD,S,N,_=load(open('/tmp/mf25-resonance-square-class-divisor-affine.pkl','rb'))
_,_,parts=load(open('/tmp/mf25-resonance-compact-W-spurious-guard-surface.pkl','rb'))
K=fmpq_mpoly_ctx.get(('b','r','J','q'));rd=lambda D:K.from_dict({e[:3]+(e[4],):v for e,v in D.items()})
W,D,P,Q,S=map(rd,(W,DD,S,N,s0));P=P//W;Q=Q//D
T=K.from_dict(next(P for P,m,i in parts if len(i)==3))
Dp={**{str(k):rd(H[k])for k in (19,18,15)},'W':W,'P':P,'Q':Q,'s0':S,'guard':T}
c=lambda P,j:K.from_dict({e[:3]+(0,):v for e,v in P.to_dict().items()if e[3]==j})
Dp['qpivot']=c(S,1)
V=fmpq_mpoly_ctx.get(('G','V','h','z'));G,U,h,z=V.gens()
def tr(P,pole):
 A={};d=P.degrees()[3]
 for(i,j,k,l),c in P.to_dict().items():
  zexp=i+j-k+2*l if pole else -i-j+k-l
  a,b,e,f=(k,l,-4*i-3*j+4*k-3*l,zexp)
  A[a,b,e,f]=c
 m,n=min(e[2]for e in A),min(e[3]for e in A)
 g=4+27*z if pole else 4*z+27
 U=V.constant(0)
 S=[g**i for i in range(d+1)]
 for (i,j,k,l),c in A.items():U+=V.from_dict({(i,j,k-m,l-n):c})*S[d-j]
 return (m,n),U
p=(fmpq(-1,24),fmpq(3),0,0)
O={}
for n,pole,unit in [('small',False,False),('pole',True,False),('unit',False,True)]:
 print(n,flush=True)
 D={k:tr(F,pole)for k,F in Dp.items()}
 def ev(F):
  if not unit:return V.constant(F(*p))
  T={}
  for (i,j,k,l),a in F.to_dict().items():
   if not k:T[0,0,0,l]=T.get((0,0,0,l),0)+a*p[0]**i*p[1]**j
  return V.from_dict(T)
 def fac(P):return [(str(g)if g.total_degree()<12 else g.degrees(),e)for g,e in P.factor()[1]]if P else 'zero'
 for k,(e,F) in D.items():print(k,e,'value',fac(ev(F)),flush=True)
 S=[(k,[ev(D[k][1].derivative(i))for i in (0,1)])for k in ('19','18','15','s0','guard')]
 for (i,(a,b)),(j,(c,d)) in combinations(S,2):print('normal rank',i,j,fac(a*d-b*c),flush=True)
 O[n]={k:(e,F.to_dict())for k,(e,F)in D.items()}
dump(O,open('/tmp/mf25-tropical-br-Gminus24-groups.pkl','wb'))
