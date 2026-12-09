"""Exact removal of the common b/r components and check of its guards."""
from flint import ctx,fmpq_mpoly_ctx
from pickle import load,dump
ctx.threads=1
D,T,X,G,S=load(open('/tmp/mf25-resonance-one-parameter-common-zero-resultants.pkl','rb'))
M=fmpq_mpoly_ctx.get(('b','r'))
def cov(h,k=None):return M.from_dict({i[:2]:v for i,v in h.items() if k is None or i[2]==k})
A,B,C=[cov(f,0) for f in S]
Q0,Q1=[cov(X[19],j) for j in (0,1)]
L=[cov(G,j) for j in range(max(t[2] for t in G)+1)]
K0=A.gcd(B).gcd(C)
H=K0.factor()[1]
print('common curves exactly',[(f.degrees(),e) for f,e in H],flush=True)
for w,e in H:
 u,v=Q1%w,Q0%w
 ans=M.constant(0);m=M.constant(1)
 for h in L[::-1]:
  ans=(ans*(-v)+(h%w)*m)%w;m=(m*u)%w
 print('factor',w.degrees(),'q19 slope identically zero',not u,'guard numerator identically zero',not ans,flush=True)
 assert not u or not ans
A,B,C=[x//K0 for x in (A,B,C)]
assert A.gcd(B).total_degree()==0 and A.gcd(C).total_degree()==0
dump(([x.to_dict() for x in (A,B,C)],K0.to_dict(),[(f.to_dict(),e) for f,e in H]),open('/tmp/mf25-resonance-common-zero-curves.pkl','wb'))
