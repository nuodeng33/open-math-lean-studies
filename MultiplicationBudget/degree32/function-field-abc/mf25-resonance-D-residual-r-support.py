"""Bound characteristic-zero r support of ordinary residual intersections."""
from pickle import load,dump
from flint import fmpq_poly,fmpq_mpoly_ctx,nmod_mpoly_ctx,fmpz_mod_poly_ctx,ctx
ctx.threads=1
_,_,_,_,_,G0,H0,C0=load(open('/tmp/mf25-resonance-compact-D-param-projection.pkl','rb'))
N0=load(open('/tmp/mf25-resonance-D-exact-small.pkl','rb'))['residual']
assert not any(i for i,j in N0)
N=fmpq_poly([N0.get((0,j),0) for j in range(1+max(j for i,j in N0))])
Pr=(N//N.gcd(N.derivative())).numer().factor()[1]
S=[(list(f),f.degree()) for f,k in Pr]
E=fmpq_mpoly_ctx.get(('b','r'))
Q0=E.from_dict({e[:2]:v for e,v in C0.items()})
V0=[(E.from_dict({e[:2]:v for e,v in H.items()})//Q0).to_dict() for H in H0.values()]
print('exact first norm r factors', [d for f,d in S],flush=True)
for p in (65537,65539,65543):
 K=nmod_mpoly_ctx.get(('b','r'),p);M=fmpz_mod_poly_ctx(p)
 def cv(v):return v%p if isinstance(v,int) else int(v.numerator)*pow(int(v.denominator),-1,p)%p
 rd=lambda P:K.from_dict({e[:2]:cv(v) for e,v in P.items()})
 A,B,D=[rd(U) for U in V0]
 F=A.resultant(D,'b').gcd(B.resultant(D,'b'))
 Q=M([int(F[(0,i)]) for i in range(F.degrees()[1]+1)])
 keep=[]
 for f,d in S:
  R=M(f)
  # Units of reduction require constant check between Fp and Q.
  if R.degree()!=d or not (Q%R):keep.append((f,d))
 S=keep
 print('proven remaining possible r degrees at',p,[d for f,d in S],flush=True)
dump(S,open('/tmp/mf25-resonance-D-residual-r-support.pkl','wb'))
