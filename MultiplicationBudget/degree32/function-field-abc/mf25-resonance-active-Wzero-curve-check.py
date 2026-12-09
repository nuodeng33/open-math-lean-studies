"""Do exact q resultants, then use W's quadratic relation for same-b compatibility."""
from flint import fmpq_mpoly_ctx,ctx
from pickle import load,dump
from sys import argv
ctx.threads=1
free=argv[1] if len(argv)>1 else 'k'
names,P0,G0,H=load(open(f'/tmp/mf25-resonance-active-Wzero-project-{free}.pkl','rb'))
K=fmpq_mpoly_ctx.get(names)
P=K.from_dict(P0);G=K.from_dict(G0);Y={n:K.from_dict(x) for n,x in H.items()}
b=K.gens()[0]
def co(X,e):
 return K.from_dict({(0,)+k[1:]:a for k,a in X.to_dict().items() if k[0]==e})
def sat(X,g):
 while X and (d:=X.gcd(g)).total_degree()>0:X=X//d
 return X
a=co(P,2)
def rem(X):
 while X and (k:=X.degrees()[0])>1:X=sat(a*X-co(X,k)*b**(k-2)*P,a)
 return X
H={}
for n in (18,15):
 pol=Y[19].resultant(Y[n],'q')
 pol=rem(sat(pol,G))
 assert pol
 print('q projection and W reduction',n,pol.degrees(),len(pol.to_dict()),flush=True)
 H[n]=pol
A,B=H[18],H[15]
S=co(A,1)*co(B,0)-co(A,0)*co(B,1)
A0=P.resultant(A,'b');B0=P.resultant(B,'b')
F=A0.gcd(B0).gcd(S)
print('common r/g projection',F.degrees(),[(f.degrees(),m) for f,m in F.factor()[1]],flush=True)
dump((names,P.to_dict(),G.to_dict(),{i:X.to_dict() for i,X in H.items()},F.to_dict()),open(f'/tmp/mf25-resonance-active-Wzero-curve-check-{free}.pkl','wb'))
