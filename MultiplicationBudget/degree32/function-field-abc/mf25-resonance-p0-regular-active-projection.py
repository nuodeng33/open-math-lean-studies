"""Detect finite exceptional centers of r=1, p=0 without using residue parity."""
from flint import ctx,fmpq_mpoly_ctx
from pickle import load,dump
ctx.threads=1
names,G0,B0,U=load(open('/tmp/mf25-resonance-p0-one-parameter-q-remainders.pkl','rb'))
K=fmpq_mpoly_ctx.get(names);G=K.from_dict(G0);B=K.from_dict(B0);R={n:K.from_dict(X) for n,X in U.items()}
def sat(x,g):
 while x and (a:=x.gcd(g)).total_degree()>0:x=x//a
 return x
N=sat(B.resultant(R[18],'q'),G)
M=sat(B.resultant(R[15],'q'),G)
K0=N.gcd(M)
print('joint base curve factors',[(f.degrees(),m) for f,m in K0.factor()[1]],flush=True)
X=sat(R[18].resultant(R[15],'q'),G)
print('same-q compatibility gcd',[(f.degrees(),m) for f,m in K0.gcd(X).factor()[1]],flush=True)
dump((names,G.to_dict(),[x.to_dict() for x in (N,M,X)],K0.to_dict()),open('/tmp/mf25-resonance-p0-regular-active-projection.pkl','wb'))
