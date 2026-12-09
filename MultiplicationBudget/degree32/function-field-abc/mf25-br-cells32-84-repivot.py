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
V=fmpq_mpoly_ctx.get(('X','Y','h','k'));X,Y,h,k=V.gens()
def shift(F):
 D=F.to_dict()
 sh=[min(e[i] for e in D)for i in range(4)]
 return tuple(sh),V.from_dict({tuple(x-y for x,y in zip(e,sh)):c for e,c in D.items()})
def tr(P,cell):
 F={}
 for(i,j,k,l),c in P.to_dict().items():
  e=(k,-i-j+k-l,-4*i-3*j+4*k-3*l,-l)if cell==32 else(k,j,-i-j+2*k-l,-l)
  assert e not in F
  F[e]=c
 m=tuple(min(e[i]for e in F)for i in range(4))
 return m,V.from_dict({tuple(x-y for x,y in zip(e,m)):c for e,c in F.items()})
def axis(F,k):return V.from_dict({e:c for e,c in F.to_dict().items()if e[k]==0})
O={}
for cell,p0 in [(32,(fmpq(-1,24),fmpq(-27,4))),(84,(fmpq(-153,512),fmpq(4,3)))]:
 print('cell',cell,flush=True)
 p=(*p0,0,0)
 D0={j:tr(F,cell)for j,F in Dp.items()}
 F={j:F for j,(e,F)in D0.items()};S,T,A=map(F.get,('s0','guard','qpivot'))
 extra={}
 for j in (2,3):
  A0,B0=axis(S,j),axis(T,j);d=A0.gcd(B0); L,M=B0//d,A0//d; E=L*S-M*T
  if not E:continue
  D,E=shift(E)
  print('repivot',j,'shift',D,'multipliers',L(*p),M(*p),flush=True)
  F['E'+str(j)]=E; extra[j]=(D,L.to_dict(),M.to_dict(),E.to_dict())
 for n,U in F.items():
  vals=[U.derivative(i)(*p)for i in range(4)]
  print(n,D0.get(n,(None,None))[0],U(*p),vals,flush=True)
 for n,m in combinations([k for k in F if k in ('19','18','15','s0','guard')or k.startswith('E')],2):
  a,b=[F[n].derivative(i)(*p)for i in(0,1)];c,d=[F[m].derivative(i)(*p)for i in(0,1)]
  if a*d-b*c:print('det',n,m,a*d-b*c,flush=True)
 O[cell]=({j:(e,F.to_dict())for j,(e,F)in D0.items()},extra)
dump(O,open('/tmp/mf25-br-cells32-84-repivot.pkl','wb'))
