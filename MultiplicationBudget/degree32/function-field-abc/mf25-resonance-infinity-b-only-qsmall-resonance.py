from pickle import load,dump
from flint import fmpq,fmpq_mpoly_ctx,ctx
from math import comb
ctx.threads=1
_,_,rows,_,s0,_,_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
_,W0,_,_=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
_,DD,S,N,_=load(open('/tmp/mf25-resonance-square-class-divisor-affine.pkl','rb'))
_,_,parts=load(open('/tmp/mf25-resonance-compact-W-spurious-guard-surface.pkl','rb'))
K=fmpq_mpoly_ctx.get(('b','r','J','q')); rq=lambda D:K.from_dict({e[:3]+(e[4],):v for e,v in D.items()})
W,D,P,Q,S0=map(rq,(W0,DD,S,N,s0));P=P//W;Q=Q//D
T=K.from_dict(next(P for P,m,i in parts if len(i)==3))
V={'19':rq(rows[19]),'18':rq(rows[18]),'15':rq(rows[15]),'W':W,'P':P,'Q':Q,'s0':S0,'T':T}
R=fmpq(2,3);Z=fmpq_mpoly_ctx.get(('A','B','u','v'))
def tr(T):
 A={}
 for (b,r,J,q),v in T.to_dict().items():
  for i in range(r+1):
   e=tuple(map(int,(i,q,J+q-b,3*q-b+i)))
   A[e]=A.get(e,0)+v*comb(int(r),i)*R**(r-i)
 A={e:v for e,v in A.items() if v}
 u=min(e[2]for e in A);w=min(e[3]for e in A)
 return (u,w),Z.from_dict({(i,j,k-u,l-w):v for (i,j,k,l),v in A.items()})
X={n:tr(T)for n,T in V.items()};R=None
for n,(m,T) in X.items():
 L=Z.from_dict({(i,j,0,0):v for (i,j,k,l),v in T.to_dict().items() if not k and not l})
 print(n,m,'degrees',T.degrees(),'constant in u,v factors',[(str(v),m) for v,m in L.factor()[1]] if L else 'zero',flush=True)
 if not L:
  supp=set((k,l)for i,j,k,l in T.to_dict());minim=[(k,l)for k,l in supp if not any(a<=k and b<=l and (a,b)!=(k,l)for a,b in supp)]
  print(' minimal support',sorted(minim),flush=True)
print('factor reduced at u=v=0 h=0 chart',flush=True)
dump({n:(e,T.to_dict())for n,(e,T) in X.items()},open('/tmp/mf25-resonance-infinity-b-only-qsmall-resonance.pkl','wb'))
