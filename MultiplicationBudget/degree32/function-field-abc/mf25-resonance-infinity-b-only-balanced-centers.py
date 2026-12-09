from pickle import load,dump
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
D=load(open('/tmp/mf25-resonance-infinity-b-only-faces.pkl','rb'))
_,_,rows,_,s0,_,_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
K=fmpq_mpoly_ctx.get(('r','U','V'));r,u,v=K.gens()
def face(X):
 M=max(b-J-q for b,r,J,_,q,*_ in X)
 return K.from_dict({(r,J,q):c for (b,r,J,_,q,*_),c in X.items() if b-J-q==M})
def cf(F,j):
 return K.from_dict({(i,k,0):v for (i,k,l),v in F.to_dict().items() if l==j})
H=[face(rows[j])for j in (19,18,15)]
S=face(s0)
assert [H.degrees()[2]for H in [S,*H]]==[1,1,1,1]
R=[S.resultant(X,'V') for X in H]
G=R[0].gcd(R[1]).gcd(R[2])
print('with s0 leading loss: V-resultant degrees',[X.degrees()for X in R],flush=True)
print('projected common factors',[ (X.degrees(),m,str(X)if X.total_degree()<9 else '')for X,m in G.factor()[1]],flush=True)
print('s0 V-pivot factor support',[(X.degrees(),m,str(X) if X.total_degree()<9 else '')for X,m in cf(S,1).factor()[1]],flush=True)
dump(([X.to_dict()for X in [S,*H]],[X.to_dict()for X in R],G.to_dict()),open('/tmp/mf25-resonance-infinity-b-only-balanced-centers.pkl','wb'))
