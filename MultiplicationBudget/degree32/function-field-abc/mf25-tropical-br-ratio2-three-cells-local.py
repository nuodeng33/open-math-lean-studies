from pickle import load,dump
from flint import fmpq,fmpq_mpoly_ctx,ctx
ctx.threads=1
D=load(open('/tmp/mf25-tropical-br-ratio2-three-cells.pkl','rb'))
K=fmpq_mpoly_ctx.get(('L','u','v','w'));p=(fmpq(-7,81),0,0,0)
def tr(P,cols):
 T={}; 
 for (i,j,k,l),v in P.items():
  e=(i,)+tuple(sum(o*t for o,t in zip((j,k,l),col))for col in cols)
  T[e]=T.get(e,0)+v
 T={e:v for e,v in T.items()if v}
 m=[min(e[i]for e in T)for i in (1,2,3)]
 return m,K.from_dict({(i,j-m[0],k-m[1],l-m[2]):v for(i,j,k,l),v in T.items()})
C={}
# c<a: a=uw, b=v, c=u; c>a: a=u,b=vw,c=uv
for k,Y in [('less',((1,0,1),(0,1,0),(1,0,0))),('more',((1,0,1),(0,1,1),(0,1,0)))]:
 print(k,flush=True);N={}
 for n,(e,P) in D.items():
  m,F=tr(P,Y)
  X=K.from_dict({(i,0,0,0):v for (i,j,k,l),v in F.to_dict().items()if not j and not k and not l})
  print(n,m,'leading base forms',[(str(f),d)for f,d in X.factor()[1]]if X else 'zero',
  'gradient',[F.derivative(i)(*p)for i in range(4)],flush=True)
  N[n]=(m,F.to_dict())
 C[k]=N
dump(C,open('/tmp/mf25-tropical-br-ratio2-three-cells-local.pkl','wb'))
