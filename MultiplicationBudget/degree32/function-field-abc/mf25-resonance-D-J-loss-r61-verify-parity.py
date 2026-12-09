from pickle import load,dump
from flint import fmpz,fmpq_poly,fmpz_mod_poly_ctx,nmod_mpoly_ctx,ctx
from itertools import combinations
ctx.threads=1
roots=load(open('/tmp/mf25-resonance-D-J-loss-same-b.pkl','rb')); coeffs,B=next((a,b) for a,b in roots if len(a)==62)
b0=-fmpq_poly(B[0])
_,_,rows,_,s0,_,_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
_,W0,_,_=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
R=[s0,rows[19],rows[18],rows[15],W0]
def cv(v,p):return int(v)%p if isinstance(v,(int,fmpz)) else int(v.numerator)*pow(int(v.denominator),-1,p)%p
# Verify the only coefficient degree drop needed for the full
# leading J-degree certificate in the s0/H19 q-resultant.
P=fmpq_poly(coeffs); rvec=fmpq_poly([0,1])
X=[fmpq_poly([1])];RR=X[:]
for k in range(1,1+max(e[0] for e in s0)):X.append(X[-1]*b0%P)
for k in range(1,1+max(e[1] for e in s0)):RR.append(RR[-1]*rvec%P)
D0={}
for (i,j,k,_,l,*_),v in s0.items():
 if k>=2:D0[k,l]=(D0.get((k,l),fmpq_poly()) + v*X[i]*RR[j])%P
assert not any(D0.values())
print('exact s0 J degree <=1 at r61 center',flush=True)
from itertools import combinations
p=65537; Z=fmpz_mod_poly_ctx(p); K=nmod_mpoly_ctx.get(('J','q'),p)
P1=Z(coeffs); r=49736
assert not P1(r) and P1.derivative()(r)
z=Z([cv(v,p) for v in b0]); b=int(z(r))
def rd(U):
 D={}
 for (i,j,k,_,l,*_),v in U.items():D[k,l]=(D.get((k,l),0)+cv(v,p)*pow(b,i,p)*pow(r,j,p))%p
 return K.from_dict(D)
U=list(map(rd,R));W=U.pop()
assert W and [u.degrees() for u in U]==[(1,1),(2,2),(2,4),(3,4)]
for U1,d in zip(R[1:4],(2,4,4)):
 assert max(e[4] for e in U1)==d
V=[A.resultant(B,'q') for A,B in combinations(U,2)]
assert V[0].degrees()==(4,0)
G=K.constant(0)
for S in V:G=G.gcd(S)
assert G.degrees()==(2,0)
x={e:int(v) for e,v in G.to_dict().items()}
disc=(x[1,0]**2-4*x[2,0]*x[0,0])%p
assert pow(disc,(p-1)//2,p)==p-1
print('modular good place',p,'r=',r,'b=',b,'full-degree s0/H19 J-resultant degree',V[0].degrees()[0],flush=True)
print('common monic J support',G,'nonsquare discriminant',disc,flush=True)
