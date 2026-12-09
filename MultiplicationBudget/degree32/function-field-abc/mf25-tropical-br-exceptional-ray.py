from pickle import load
from sympy import Matrix,ZZ
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.normalforms import smith_normal_decomp
from flint import fmpq,fmpq_mpoly_ctx,ctx
ctx.threads=1
_,_,rows,_,s0,*_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
_,W0,_,_=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
_,DD,S,N,_=load(open('/tmp/mf25-resonance-square-class-divisor-affine.pkl','rb'))
K=fmpq_mpoly_ctx.get(('b','r','J','q'));L=fmpq_mpoly_ctx.get(('B','U','q'))
rd=lambda D:K.from_dict({e[:3]+(e[4],):v for e,v in D.items()})
W,D,P,Q,T=map(rd,(W0,DD,S,N,s0));P=P//W;Q=Q//D
R=Matrix([[1,0,0],[-2,-3,0],[0,-2,0],[0,0,1]])
def form(F,n):
 w=(4,2,-3,0);D=F.to_dict(); M=max(sum(a*b for a,b in zip(e,w))for e in D)
 e0=next(e for e in D if sum(a*b for a,b in zip(e,w))==M)
 V={}
 for e,c in D.items():
  if sum(a*b for a,b in zip(e,w))==M:
   x=R.gauss_jordan_solve(Matrix([a-b for a,b in zip(e,e0)]))[0]
   assert all(v.is_Integer for v in x)
   V[tuple(map(int,x))]=c
 ll=[min(e[j]for e in V)for j in range(3)]
 return M,L.from_dict({tuple(x-y for x,y in zip(e,ll)):v for e,v in V.items()})
for n,X in [('W',W),('P',P),('Q',Q),('s0',T),*[(str(i),rd(rows[i]))for i in (19,18,15)]]:
 m,U=form(X,n);E={}
 for (b,r,j),v in U.to_dict().items():E[0,r,j]=E.get((0,r,j),0)+v*fmpq(-1,6)**b
 E=L.from_dict(E)
 print(n,m,'factors',[(str(P),e)for P,e in U.factor()[1]], 'at B constant',[(str(P),e)for P,e in E.factor()[1]]if E else 'zero',flush=True)
