from pickle import load,dump
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
ns,D=load(open('/tmp/mf25-generic-lost-s23-scout.pkl','rb'));K=fmpq_mpoly_ctx.get(ns)
_,_,_,O=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
F=K.from_dict(O['freeze']);si=ns.index('s');ti=ns.index('tau')
n0=K.from_dict({e:v for e,v in F.to_dict().items()if not e[si] and not e[ti]})
def c(P,n,i):
 j=ns.index(n);return K.from_dict({e[:j]+(0,)+e[j+1:]:v for e,v in P.to_dict().items()if e[j]==i})
out={}
for mode,(Y0,P,R,G)in D.items():
 Y=K.from_dict(Y0);H=K.from_dict(P[19]);GG=K.from_dict(G)
 L=[n0,c(H,'s',0),c(H,'s',1)]
 T=[]
 for i,V in enumerate(L):
  A=Y.resultant(V,'J0');T.append(A)
  print(mode,i,A.degrees(),len(A.to_dict()),flush=True)
 C=T[0].gcd(T[1]).gcd(T[2])
 print('gcd',mode,[(F.degrees(),j)for F,j in C.factor()[1]],flush=True)
 out[mode]=([T1.to_dict()for T1 in T],C.to_dict(),[V.to_dict()for V in L])
 dump((ns,out),open('/tmp/mf25-generic-lost-s23-odd-constantJ.pkl','wb'))
