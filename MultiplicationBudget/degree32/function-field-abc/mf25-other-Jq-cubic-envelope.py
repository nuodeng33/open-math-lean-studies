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
from itertools import combinations
C=fmpq_mpoly_ctx.get(('rho','X','Y','u','v'));rho,X,Y,u,v=C.gens()
rc=3*rho**3-6*rho**2+9*rho-4
r=rho+Y;b=2*rho-rho*rho/2-fmpq(5,6)+X
R=[C.constant(1)];B=[C.constant(1)]
for i in range(30):
 R.append((R[-1]*r)%rc);B.append((B[-1]*b)%rc)
O={}
for name,P in Dp.items():
 m=P.degrees()[2];n=P.degrees()[3];E={}
 for(i,j,k,l),c in P.to_dict().items():
  key=m-k,n-l
  E[key]=E.get(key,C.constant(0))+c*B[i]*R[j]
 V={}
 for (k,l),F in E.items():
  F=F%rc
  for(a,i,j,_,_),c in F.to_dict().items():V[a,i,j,k,l]=c
 A={e[1:]for e in V}
 deg=sorted(A,key=lambda a:(sum(a),a));L=[]
 for e in deg:
  if not any(all(a<=b for a,b in zip(f,e))for f in L):L.append(e)
 print(name,(m,n),'terms',len(V),'minimal',len(L),[(e,str(C.from_dict({(f[0],0,0,0,0):c for f,c in V.items()if f[1:]==e})))for e in L],flush=True)
 O[name]=((m,n),V,L)
dump(O,open('/tmp/mf25-other-Jq-cubic-envelope.pkl','wb'))
