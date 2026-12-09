from pickle import load,dump
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
ns,W,D,O=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
K=fmpq_mpoly_ctx.get(ns);I={n:K.from_dict(P)for n,P in O.items()};G=K.from_dict(W)*K.from_dict(D)
def c(P,n,i):
 j=ns.index(n)
 return K.from_dict({e[:j]+(0,)+e[j+1:]:v for e,v in P.to_dict().items()if e[j]==i})
def sat(P,G):
 while P and (g:=P.gcd(G)).total_degree()>0:P=P//g
 return P
def rep(P,n,L,M):
 j=ns.index(n);d=P.degrees()[j]
 return sum((c(P,n,i)*(-M)**i*L**(d-i)for i in range(d+1)),K.constant(0))
a,b=c(c(I[17],'t',1),'J0',1),c(c(I[17],'t',1),'J0',0)
# Generic lost t17, where J is reconstructed from t17 lead and
# the ordinary s23 slope is still nonzero as a function.
P={n:rep(F,'J0',a,b)for n,F in I.items()}
GG=a*rep(G,'J0',a,b)

S={0:c(P[23],'s',0),1:c(P[23],'s',1)}
R={}
for mode in (0,1):
 L,M=c(S[mode],'q',1),c(S[mode],'q',0)
 if not L:
  print('mode',mode,'q slope identically zero',flush=True);continue
 GG0=L*rep(GG,'q',L,M)
 V=sat(rep(S[1-mode],'q',L,M),GG0)
 U=sat(rep(c(P[17],'t',0),'q',L,M),GG0)
 print('mode',mode,'b,r eqs',V.degrees(),U.degrees(),'gcd',[(f.degrees(),n)for f,n in V.gcd(U).factor()[1]],flush=True)
 Y=sat(rep(P[19],'q',L,M),GG0)
 Z=sat(U.resultant(V,'b'),GG0)
 print('mode',mode,'r support',[(str(f)if f.total_degree()<8 else f.total_degree(),n)for f,n in Z.factor()[1]] if Z else 'zero',flush=True)
 # Nonconstant tau needs s transcendental on the finite base
 # projection. Degree is automatically even when n0!=0.
 n0=sat(rep(c(c(P['freeze'],'tau',0),'s',0),'q',L,M),GG0)
 V0=[U,V,n0,c(Y,'s',0),c(Y,'s',1)]
 Z0=K.constant(0)
 for F0 in V0[1:]:
  J0=V0[0].resultant(F0,'b')
  Z0=Z0.gcd(J0)
 print('mode',mode,'odd necessary support',[(str(f)if f.total_degree()<8 else f.total_degree(),n)for f,n in Z0.factor()[1]] if Z0 else 'zero',flush=True)
 R[mode]=([F0.to_dict() for F0 in V0],GG0.to_dict(),Z0.to_dict())
dump((ns,R),open('/tmp/mf25-generic-lost-ts-double-odd.pkl','wb'))
