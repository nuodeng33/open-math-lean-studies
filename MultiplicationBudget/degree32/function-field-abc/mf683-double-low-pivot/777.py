import pickle
from flint import fmpq_mpoly_ctx,fmpz_mpoly_ctx,fmpq
C=fmpq_mpoly_ctx.get(('r','b'))
r,b=C.gens()
Cz=fmpz_mpoly_ctx.get(('r','b'))
rows,GG,RR=pickle.load(open('mf776-d0-and-d1-zero.pkl','rb'))
U,V=(C.from_dict({k:fmpq(int(c)) for k,c in E.items()}) for E in rows)
F=U.gcd(V)
print('actual common curve factor degrees',[(f.degrees(),e) for f,e in F.factor()[1]],flush=True)
Ta=pickle.load(open('mf750-wall-bounded-k-resultants.pkl','rb'))
H=next(f for f,e in Cz.from_dict({(i,j):int(c) for (i,j,k),c in Ta[1].items()}).factor()[1] if f.degrees()==(11,6))
HH=C.from_dict({k:fmpq(int(c)) for k,c in H.to_dict().items()})
assert F.gcd(HH).total_degree()==0
print('this common curve coincides with 679 plane factor',F.gcd(HH).degrees(),flush=True)
D=pickle.load(open('mf772-bounded-low-cramer-minors.pkl','rb'))
def co(W,k0):
 return C.from_dict({(i,j):fmpq(c) for (i,j,k),c in W.items() if k==k0})
N,K=-co(D[0],0),co(D[0],1)
for j in (2,3):
 degree=max(k for i,l,k in D[j])
 pol=sum((co(D[j],k)*N**k*K**(degree-k) for k in range(degree+1)),C.constant(0))
 assert F.gcd(pol).degrees()==(11,6)
 print('alternate rank numerator versus common plane and off curve',j,pol.degrees(),F.gcd(pol).degrees(),flush=True)
