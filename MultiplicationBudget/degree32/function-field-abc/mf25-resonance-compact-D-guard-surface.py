"""Identify any exact excluded guard surface underlying the D=0 common curve."""
from pickle import load,dump
from flint import fmpq_mpoly_ctx,ctx
from itertools import combinations
ctx.threads=1
ns,_,_,_=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
_,a0,b0,c0,d0,G0,_,C0=load(open('/tmp/mf25-resonance-compact-D-param-projection.pkl','rb'))
_,_,_,M0=load(open('/tmp/mf25-resonance-compact-D-normal-jacobian.pkl','rb'))
K=fmpq_mpoly_ctx.get(('b','r','J0','q'))
rd=lambda P:K.from_dict({e[:3]+(e[4],):a for e,a in P.items()})
a,b,c,d,G,C=map(K.from_dict,(a0,b0,c0,d0,G0,C0))
_,W,_,_=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
_,dd,p,n,s=load(open('/tmp/mf25-resonance-square-class-divisor-affine.pkl','rb'))
W,D,S,N=map(rd,(W,dd,p,n))
assert not S%W and not N%D
_,_,parts=load(open('/tmp/mf25-resonance-compact-W-spurious-guard-surface.pkl','rb'))
T=K.from_dict(next(f for f,m,n in parts if len(n)==3))
def coeff(x,i,k):return K.from_dict({e[:i]+(0,)+e[i+1:]:v for e,v in x.to_dict().items() if e[i]==k})
def ev(F,i,A,B):
 if not F:return F
 d=F.degrees()[i]
 return sum((coeff(F,i,k)*(-B)**k*A**(d-k) for k in range(d+1)),K.constant(0))
for label,f in [('P',S//W),('Q',N//D),('old guard surface C0',T)]:
 x=ev(ev(f,2,a,b),3,c,d)%C
 print(label,'center value degree',x.degrees(),len(x.to_dict()),flush=True)
M=[[K.from_dict(x) for x in row] for row in M0];R=[]
for i,j in combinations(range(3),2):
 for k,l in combinations(range(3),2):
  x=(M[i][k]*M[j][l]-M[i][l]*M[j][k])%C
  if x:
   R.append(x)
   print('nonzero 2x2 minor',i,j,k,l,x.degrees(),len(x.to_dict()),flush=True)
   if len(R)==2:break
 if len(R)==2:break
dump((C.to_dict(),[x.to_dict() for x in R]),open('/tmp/mf25-resonance-compact-D-guard-surface.pkl','wb'))
