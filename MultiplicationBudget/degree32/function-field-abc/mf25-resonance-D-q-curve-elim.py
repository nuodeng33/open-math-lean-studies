from pickle import load,dump
from flint import fmpq_mpoly_ctx,nmod_mpoly_ctx,ctx
ctx.threads=1
_,_,rows,*_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
_,W,_,_=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
_,a,b,s,t,_,_,_=load(open('/tmp/mf25-resonance-compact-D-param-projection.pkl','rb'))
K=fmpq_mpoly_ctx.get(('b','r','J','q'))
rd=lambda P:K.from_dict({e[:3]+(e[4],):v for e,v in P.items()})
a,b,s,t,W=map(K.from_dict,(a,b,s,t,rd(W).to_dict()))
F=s.gcd(t)
assert [(g.degrees(),m) for g,m in F.factor()[1]]==[((8,17,0,0),1)]
def sat(P,G):
 while P and (d:=P.gcd(G)).total_degree()>0:P=P//d
 return P
def cf(P,i,k):return K.from_dict({e[:i]+(0,)+e[i+1:]:v for e,v in P.to_dict().items() if e[i]==k})
def JT(P):
 d=P.degrees()[2]
 return sat(sum((cf(P,2,k)*(-b)**k*a**(d-k) for k in range(d+1)),K.constant(0)),a*W)
H=[JT(rd(rows[k])) for k in (19,18,15)]
print('q high rows', [h.degrees() for h in H],flush=True)
G=a*W
R=[]
for i,j in ((0,1),(0,2),(1,2)):
 T=sat(H[i].resultant(H[j],'q'),G)
 rem=T%F
 assert rem
 print('q pair resultant',i,j,T.degrees(),'remainder',rem.degrees(),len(rem.to_dict()),flush=True)
 R.append(T.to_dict())
 dump((F.to_dict(),[h.to_dict() for h in H],G.to_dict(),R),open('/tmp/mf25-resonance-D-q-curve-elim.pkl','wb'))
