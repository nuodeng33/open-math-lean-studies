"""Active p0/r-unit W-zero projection; reduce every row at 12b²+1."""
from flint import fmpq_mpoly_ctx,ctx
from pickle import load,dump
from sys import argv
ctx.threads=1
m=argv[1] if len(argv)>1 else 'k'
names,_,W0,D0,Y=load(open(f'/tmp/mf25-resonance-p0-Wzero-{m}.pkl','rb'))
K=fmpq_mpoly_ctx.get(names);b,g,s,q,t,tau=K.gens();P=12*b*b+1
def rem(X):return X%P
def c(X,j,e):
 return K.from_dict({k[:j]+(0,)+k[j+1:]:a for k,a in X.to_dict().items() if k[j]==e})
def pair(X,Y,j):return rem(c(X,j,1)*c(Y,j,0)-c(X,j,0)*c(Y,j,1))
D=rem(K.from_dict(D0));W=rem(K.from_dict(W0))
print('odd/low pivots',W.degrees(),D.degrees(),flush=True)
if not W:raise SystemExit()
H={i:rem(K.from_dict(x)) for i,x in Y.items()}
T=c(H[17],4,1)
R={n:pair(H[17],H[n],4) for n in (19,18,15)}
R.update({n:H[n] for n in (23,'freeze')})
a,b0=c(R[23],2,1),c(R[23],2,0)
G=rem(W*D*T*a*b0)
U={i:pair(R[23],X,2) for i,X in R.items() if i not in (23,'freeze')}
U['freeze']=rem(a*a*c(R['freeze'],2,0)-a*b0*c(R['freeze'],2,1)+b0*b0*c(R['freeze'],2,2))
print('guard and projected rows',G.degrees(),[(i,X.degrees()) for i,X in U.items()],flush=True)
dump((names,P.to_dict(),W.to_dict(),D.to_dict(),{i:X.to_dict() for i,X in H.items()},G.to_dict(),{i:X.to_dict() for i,X in U.items()}),open(f'/tmp/mf25-resonance-p0-Wzero-project-{m}.pkl','wb'))
