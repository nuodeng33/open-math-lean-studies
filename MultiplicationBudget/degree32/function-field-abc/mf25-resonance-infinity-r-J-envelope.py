from pickle import load
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
_,_,rows,_,s0,_,_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
_,W,D,_=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
_,DD,S,N,_=load(open('/tmp/mf25-resonance-square-class-divisor-affine.pkl','rb'))
K=fmpq_mpoly_ctx.get(('b','r','J','q'))
rd=lambda P:K.from_dict({e[:3]+(e[4],):v for e,v in P.items()})
W,D,DD,S,N,T=map(rd,(W,D,DD,S,N,s0))
V={'W':W,'D':D,'P':S//W,'Q':N//DD,'s0':T,**{str(k):rd(rows[k]) for k in (19,18,15)}}
for n,F in V.items():
 A={}
 for (b,r,J,q),v in F.to_dict().items():A.setdefault(J,{})[b,r,q]=v
 print(n,flush=True)
 for k,X in sorted(A.items()):
  h=max(e[1] for e in X);U=K.from_dict({(b,0,0,q):v for (b,j,q),v in X.items() if j==h})
  print(k,h,[(u.degrees(),e,str(u) if u.total_degree()<6 else '') for u,e in U.factor()[1]],flush=True)
