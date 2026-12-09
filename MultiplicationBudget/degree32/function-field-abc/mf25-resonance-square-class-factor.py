"""Factor the simplified square-class numerator of the ordinary affine projection."""
from flint import fmpq_mpoly_ctx,ctx
from pickle import load,dump
ctx.threads=1
names,D,S,N,U=load(open('/tmp/mf25-resonance-square-class-divisor-affine.pkl','rb'))
K=fmpq_mpoly_ctx.get(names)
D,S,N,U=map(K.from_dict,(D,S,N,U))
assert N%D==0
J=N//D
print('Exact cancellation D | N; tau = (s1*(N/D))/s0^2.',flush=True)
parts={}
for k,P in [('s1',S),('J',J),('s0',U)]:
 z,fs=P.factor()
 print(k,'unit',z,'factors',[(f.degrees(),e,len(f.to_dict())) for f,e in fs],flush=True)
 parts[k]=(z,[(f.to_dict(),e) for f,e in fs])
dump((names,parts),open('/tmp/mf25-resonance-square-class-factor.pkl','wb'))
