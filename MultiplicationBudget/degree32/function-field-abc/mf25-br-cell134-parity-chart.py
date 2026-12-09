from pickle import load,dump
from flint import fmpq,fmpq_mpoly_ctx,ctx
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
V=fmpq_mpoly_ctx.get(('x','y','z','h'));x,y,z,h=V.gens()
def tr(P):
 F={}
 for(i,j,k,l),c in P.to_dict().items():
  e=(-i-j,k,l,-3*i-2*j+3*k-l)
  assert e not in F
  F[e]=c
 m=tuple(min(e[i]for e in F)for i in range(4))
 return m,V.from_dict({tuple(x-y for x,y in zip(e,m)):c for e,c in F.items()})
D={}
for n,F in Dp.items():
 p,U=tr(F)
 L=V.from_dict({e:c for e,c in U.to_dict().items()if not e[3]})
 print(n,p,[(str(f),d) for f,d in L.factor()[1]],flush=True)
 D[n]=(p,U.to_dict(),L.to_dict())
dump(D,open('/tmp/mf25-br-cell134-parity-chart.pkl','wb'))
