from pickle import load,dump
from flint import fmpq_mpoly_ctx,nmod_mpoly_ctx,ctx
ctx.threads=1
_,_,rows,*_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
_,a0,b0,c0,d0,G0,_,C0=load(open('/tmp/mf25-resonance-compact-D-param-projection.pkl','rb'))
K=fmpq_mpoly_ctx.get(('b','r','J','q'))
rd=lambda P:K.from_dict({e[:3]+(e[4],):v for e,v in P.items()})
a,b,c,d,G,C=map(K.from_dict,(a0,b0,c0,d0,G0,C0))
def cf(F,i,k):return K.from_dict({e[:i]+(0,)+e[i+1:]:v for e,v in F.to_dict().items() if e[i]==k})
def sat(P,H):
 while P and (f:=P.gcd(H)).total_degree():P=P//f
 return P
def ev(F,j,u,v):
 n=F.degrees()[j]
 return sum((cf(F,j,k)*(-v)**k*u**(n-k) for k in range(n+1)),K.constant(0))
V=[]
for j,k in [(18,0),(18,3),(19,2),(15,2)]:
 H=rd(rows[j]).derivative(k)
 U=sat(ev(ev(H,2,a,b),3,c,d),G)
 T=U%C
 print(j,k,'raw',U.degrees(),'remainder',T.degrees(),flush=True)
 assert T
 V.append(U.to_dict())
dump((C0,G0,V),open('/tmp/mf25-resonance-D-rank-sparse.pkl','wb'))
for p in (65537,65539):
 M=nmod_mpoly_ctx.get(('b','r'),p)
 def cv(v):return int(v)%p if isinstance(v,int) else int(v.numerator)*pow(int(v.denominator),-1,p)%p
 def rd(P):return M.from_dict({e[:2]:cv(v) for e,v in P.items()})
 C1,G1=map(rd,(C0,G0)); U=list(map(rd,V))
 A=C1.resultant(G1,'b')
 for j in (0,2):
  D=C1.resultant(U[j],'b');E=C1.resultant(U[j+1],'b')
  B=D.gcd(E)
  print(p,j,'norm degrees',D.degrees(),E.degrees(),'common',B.degrees(),'off projected guard',sat(B,A).degrees(),flush=True)
