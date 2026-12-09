"""Remove false projected curves by enforcing the same q root."""
from flint import fmpq_mpoly_ctx,ctx
from pickle import load,dump
from sys import argv
ctx.threads=1
free=argv[1] if len(argv)>1 else 'k'
names,W0,G0,Y0=load(open(f'/tmp/mf25-resonance-active-Wzero-project-{free}.pkl','rb'))
_,_,_,H0,F0=load(open(f'/tmp/mf25-resonance-active-Wzero-curve-check-{free}.pkl','rb'))
K=fmpq_mpoly_ctx.get(names);W=K.from_dict(W0);G=K.from_dict(G0)
Y={n:K.from_dict(x) for n,x in Y0.items()};H={n:K.from_dict(x) for n,x in H0.items()};F=K.from_dict(F0)
b,r,g,s,q,t,tau=K.gens()
def c(x,j,e):
 return K.from_dict({i[:j]+(0,)+i[j+1:]:a for i,a in x.to_dict().items() if i[j]==e})
def sat(X,g):
 while X and (p:=X.gcd(g)).total_degree()>0:X=X//p
 return X
a=c(W,0,2)
def rem(X):
 while X and (d:=X.degrees()[0])>1:X=sat(a*X-b**(d-2)*c(X,0,d)*W,a)
 return X
B=Y[19];v=c(B,4,2);assert v
D=G*v;S={}
for n in (18,15):
 X=Y[n]
 while X and (d:=X.degrees()[4])>1:
  X=rem(sat(v*X-q**(d-2)*c(X,4,d)*B,D))
 S[n]=X
 print('q-linear',n,X.degrees(),len(X.to_dict()),flush=True)
T=rem(c(S[18],4,1)*c(S[15],4,0)-c(S[18],4,0)*c(S[15],4,1))
assert T
L=[]
for X,m in F.factor()[1]:
 if X.degrees()[2]==0:
  L.append((X.to_dict(),m,'r-only'));continue
 residual=H[18] if c(H[18],0,1)%X else H[15]
 a1,a0=c(residual,0,1),c(residual,0,0)
 if not a1%X:
  L.append((X.to_dict(),m,'b-unpinned'));continue
 Tsub=(a1*c(T,0,0)-a0*c(T,0,1))%X
 deg=tuple(map(int,Tsub.degrees()))
 print('curve',X.degrees(),'same-q identity?',not Tsub,'remainder',deg,flush=True)
 L.append((X.to_dict(),m,Tsub.to_dict()))
dump((names,D.to_dict(),T.to_dict(),L),open(f'/tmp/mf25-resonance-active-Wzero-same-q-{free}.pkl','wb'))
