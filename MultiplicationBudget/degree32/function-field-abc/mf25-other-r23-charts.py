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
Dp['qpivot']=K.from_dict({e[:3]+(0,):v for e,v in S.to_dict().items()if e[3]==1})
V=fmpq_mpoly_ctx.get(('r','h','u','k'));r,h,u,k=V.gens()
def tr(P,G):
 F={}
 for(i,j,k,l),c in P.to_dict().items():
  e={'11':(j,k-i,k-i,k) , '13':(j,k-i-l,-l,k),'14':(j,k-i-l,l,k),'12':(j,-i,-k,l)}[G]
  if G=='11':e=(j,k-i-l,k-i,k) # h is 1/q, u=q/b; actual b=1/(h*u).
  assert e not in F
  F[e]=c
 sh=tuple(min(e[i]for e in F)for i in range(4))
 return sh,V.from_dict({tuple(x-y for x,y in zip(e,sh)):c for e,c in F.items()})
O={}
for g in ('11','13','14','12'):
 print('chart',g,flush=True);OO={}
 for key,P in Dp.items():
  sh,U=tr(P,g); OO[key]=sh,U.to_dict()
  ev0={};ev1={}
  for (j,a,b,c),w in U.to_dict().items():
   if a or c or (b and g!='14'):continue
   ev0[0,0,b,0]=ev0.get((0,0,b,0),0)+w*fmpq(2,3)**j
   if j:ev1[0,0,b,0]=ev1.get((0,0,b,0),0)+j*w*fmpq(2,3)**(j-1)
  def fac(D):
   F=V.from_dict(D)
   return (str(F.factor()[0]),[(str(x),i)for x,i in F.factor()[1]]) if F else 'zero'
  print(key,sh,fac(ev0),fac(ev1),flush=True)
 O[g]=OO
dump(O,open('/tmp/mf25-other-r23-charts.pkl','wb'))
