from pickle import load,dump
from flint import fmpq,fmpq_mpoly_ctx,ctx
ctx.threads=1
D=load(open('/tmp/mf25-tropical-br-ratio2-three-cells.pkl','rb'))
K=fmpq_mpoly_ctx.get(('L','a','b','d'));L,a,b,d=K.gens()
def tr(P):
 T={(i,j+l,k,l):v for (i,j,k,l),v in P.items()}
 x,y=[min(e[i]for e in T)for i in (1,2)]
 return (x,y),K.from_dict({(i,j-x,k-y,l):v for(i,j,k,l),v in T.items()})
O={n:tr(P)for n,(e,P)in D.items()}
def grad(F,j=None):
 if j is not None:F=F.derivative(j)
 A={}
 for (i,j,k,l),v in F.to_dict().items():
  if not j and not k:A[0,0,0,l]=A.get((0,0,0,l),0)+v*fmpq(-7,81)**i
 return K.from_dict(A)
H=O['H19'][1];L=grad(H,0)
print('L pivot',[ (str(f),e)for f,e in L.factor()[1]],flush=True)
for n,(e,X) in O.items():
 id0=grad(X)
 r=[grad(X,j)*L-grad(X,0)*grad(H,j)for j in (1,2)]
 print(n,e,'leading',[(str(f),m)for f,m in id0.factor()[1]]if id0 else 'zero',
       'residual da db',[[(str(f),m)for f,m in v.factor()[1]]if v else 'zero'for v in r],flush=True)
dump({n:(e,F.to_dict())for n,(e,F)in O.items()},open('/tmp/mf25-tropical-br-ratio2-three-cells-equal.pkl','wb'))
R={}
for n,(e,F) in O.items():R[n]=[grad(F,j)*L-grad(F,0)*grad(H,j)for j in (1,2)]
D=R['H18r'][0]*R['H15r'][1]-R['H18r'][1]*R['H15r'][0]
print('first residual determinant high18 and high15:',[(str(f),m)for f,m in D.factor()[1]],flush=True)
