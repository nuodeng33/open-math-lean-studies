"""Clear t by the original high17 slope, then eliminate critical F affinely."""
from pathlib import Path
from pickle import load,dump
from flint import fmpq_mpoly_ctx,fmpq,ctx
ctx.threads=1
root=Path('/tmp')
data=load((root/'mf25-supra-mixed-pone-finite-high.pkl').open('rb'))
W,P,_=load((root/'mf25-p1-guards.pkl').open('rb'))
B=fmpq_mpoly_ctx.get(('b','r')); C=fmpq_mpoly_ctx.get(('b','r','q','t','F'))
def cv(D):return B.from_dict({tuple(map(int,k)):fmpq(int(c.numerator),int(c.denominator)) for k,c in D.items()})
def sat(f,g):
 if not f:return f
 while (h:=f.gcd(g)).total_degree()>0:f=f//h
 return f
def lift(f,k=(0,0,0)):
 return C.from_dict({tuple(map(int,s))+k:c for s,c in f.to_dict().items()})
_,low=load((root/'mf25-supra-mixed-pone-affine-1.pkl').open('rb'))
guard=cv(W)*cv(low[0])
def row(d):
 cv0={s:(cv(u),cv(v)) for s,(u,v) in d.items()}
 m=B.constant(1)
 for u,v in cv0.values():
  assert sat(v,guard).total_degree()==0
  m=m*v//m.gcd(v)
 z=C.constant(0)
 for k,(u,v) in cv0.items():z+=lift(m//v*u,k)
 return z
def c(F,i,k):
 return C.from_dict({tuple(int(x) if j!=i else 0 for j,x in enumerate(v)):a for v,a in F.to_dict().items() if v[i]==k})
F={n:row(d) for n,d in data.items()}
pivot=c(F[17],3,1); T=c(F[17],3,0)
assert pivot and list(pivot.degrees()[2:])==[0,0,0]
guard=lift(guard)*pivot
G={i:sat(pivot*c(v,3,0)-T*c(v,3,1),guard) for i,v in F.items() if i!=17}
assert all(f.degrees()[4]<=1 for f in G.values())
H,K=c(G[23],4,1),c(G[23],4,0)
assert H and K
N={n:sat(H*c(f,4,0)-K*c(f,4,1),guard) for n,f in G.items() if n!=23}
from itertools import combinations
print('critical closed t first b,r,q,F degrees',[(n,tuple(f.degrees())) for n,f in G.items()],flush=True)
print('critical affine F projections b,r,q degrees',[(n,tuple(f.degrees())) for n,f in N.items()],flush=True)
print('pairwise common trivariate degrees',[(a,b,tuple(N[a].gcd(N[b]).degrees())) for a,b in combinations(N,2)],flush=True)
dump((guard.to_dict(),{i:f.to_dict() for i,f in N.items()},H.to_dict(),K.to_dict()),
     (root/'mf25-supra-mixed-pone-finite-project.pkl').open('wb'))
