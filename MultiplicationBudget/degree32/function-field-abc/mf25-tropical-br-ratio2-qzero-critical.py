from pickle import load,dump
from flint import fmpq,fmpq_mpoly_ctx,fmpq_mat,ctx
ctx.threads=1
X,*_=load(open('/tmp/mf25-tropical-br-exceptional-ray-implicit.pkl','rb'))
D=load(open('/tmp/mf25-tropical-br-ratio2-qzero-endpoints.pkl','rb'))['qzero-edge'][0]
E=load(open('/tmp/mf25-tropical-br-ratio2-qzero-end-rank.pkl','rb'))['qzero-edge']
K=fmpq_mpoly_ctx.get(('B','U','u','v'));p=(fmpq(-1,6),fmpq(-64,27),0,fmpq(-1,24))
def tr(F):
 D={(i,j,k+l,l):c for(i,j,k,l),c in F.items()}
 m=min(e[2]for e in D);n=min(e[3]for e in D)
 return (m,n),K.from_dict({(i,j,k-m,l-n):c for(i,j,k,l),c in D.items()})
F={k:K.from_dict(v[1])for k,v in D.items()}
for n,k,P,M in E:F[n+'r']=K.from_dict(P)
for n in ('W','P','Q'):F[n]=tr(X[n][1])[1];print('extra power',n,tr(X[n][1])[0],flush=True)
for n, P in F.items():
 print(n,'value',bool(P(*p)),'gradient BB,U,u,v nonzero',[bool(P.derivative(i)(*p))for i in range(4)],flush=True)
row=[F[n]for n in ['H19','H18r','H15r','H18rr','H15rr']]
M=fmpq_mat([[T.derivative(j)(*p)for j in range(4)]for T in row]);print(M.rref(),flush=True)
dump({k:F.to_dict()for k,F in F.items()},open('/tmp/mf25-tropical-br-ratio2-qzero-critical.pkl','wb'))
