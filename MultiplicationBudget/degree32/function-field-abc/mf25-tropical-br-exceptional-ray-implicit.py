from pickle import load,dump
from flint import fmpq,fmpq_mpoly_ctx,ctx
from math import comb
ctx.threads=1
_,_,rows,_,s0,*_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
_,W0,_,_=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
_,_,parts=load(open('/tmp/mf25-resonance-compact-W-spurious-guard-surface.pkl','rb'))
_,DD,S,N,_=load(open('/tmp/mf25-resonance-square-class-divisor-affine.pkl','rb'))
K=fmpq_mpoly_ctx.get(('b','r','J','q'));V=fmpq_mpoly_ctx.get(('B','U','q','h'))
rd=lambda D:K.from_dict({e[:3]+(e[4],):v for e,v in D.items()})
W,D,P,Q,T=map(rd,(W0,DD,S,N,s0));P=P//W;Q=Q//D;T0=K.from_dict(next(P for P,m,ii in parts if len(ii)==3))
def tr(F):
 T={(i,k-2*i-j,l,-4*i-2*j+3*k):v for (i,j,k,l),v in F.to_dict().items()}
 m=min(e[1]for e in T);n=min(e[3]for e in T)
 return (m,n),V.from_dict({(i,j-m,k,l-n):v for (i,j,k,l),v in T.items()})
def cf(F,i,k):return V.from_dict({e[:i]+(0,)+e[i+1:]:v for e,v in F.to_dict().items() if e[i]==k})
def ev(F,x=fmpq(-1,6)):
 T={}
 for (i,j,k,l),v in F.to_dict().items():T[0,j,k,l]=T.get((0,j,k,l),0)+v*x**i
 return V.from_dict(T)
X={nm:tr(F)for nm,F in [('W',W),('P',P),('Q',Q),('s0',T),('guard',T0),*[(str(i),rd(rows[i]))for i in (19,18,15)]]}
H=X['19'][1]
a=ev(cf(H,3,0).derivative(0));c=ev(cf(H,3,1));assert a
print('B implicit pivot factors',[(str(f),m)for f,m in a.factor()[1]],flush=True)
G={}
for nm,(val,F) in X.items():
 F0=ev(cf(F,3,0));F1=ev(cf(F,3,1))*a-ev(cf(F,3,0).derivative(0))*c
 print(nm,val,'F0',[(str(f)if f.total_degree()<12 else f.degrees(),e)for f,e in F0.factor()[1]]if F0 else 'zero',
       'F1',[(str(f)if f.total_degree()<12 else f.degrees(),e)for f,e in F1.factor()[1]]if F1 else 'zero',flush=True)
 G[nm]=(F0.to_dict(),F1.to_dict())
dump(({n:(e,F.to_dict())for n,(e,F)in X.items()},a.to_dict(),c.to_dict(),G),open('/tmp/mf25-tropical-br-exceptional-ray-implicit.pkl','wb'))
