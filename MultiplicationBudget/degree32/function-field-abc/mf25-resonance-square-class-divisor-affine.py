"""Diagnostic reduction of the finite/pole class of tau on the ordinary s pivot."""
from flint import fmpq_mpoly_ctx,ctx
from pickle import load,dump
ctx.threads=1
names,W,D,raw=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
ns,G,m,S1,S0,T1,T0=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
assert names==ns
K=fmpq_mpoly_ctx.get(names)
s,ta=K.gens()[names.index('s')],K.gens()[names.index('tau')]
def c(f,x,i):
 j=names.index(x)
 return K.from_dict({e[:j]+(0,)+e[j+1:]:v for e,v in f.to_dict().items() if e[j]==i})
M=K.from_dict(raw['freeze'])
n0=c(c(M,'tau',0),'s',0); n1=c(c(M,'tau',0),'s',1)
d=-c(c(M,'tau',1),'s',2)
assert M==n0+s*n1-d*ta*s*s
s1,s0=map(K.from_dict,(S1,S0))
assert s0 and s1 and d
J=n0*s1-n1*s0
Q=s1*J-ta*d*s0*s0
C=K.from_dict(m['freeze'])
q=Q.gcd(C)
assert q.total_degree()==C.total_degree()
print('Cleared reference comparison: coefficients after common saturation match',flush=True)
for n,x in (('D',d),('s0',s0),('s1',s1),('N',J)):
 print(n,x.degrees(),len(x.to_dict()),flush=True)
h=J.gcd(d*s1)
print('Common factors N against D*s1',h.degrees(),len(h.to_dict()),flush=True)
dump((names,d.to_dict(),s1.to_dict(),J.to_dict(),s0.to_dict()),open('/tmp/mf25-resonance-square-class-divisor-affine.pkl','wb'))
# tau = s1*J/(d*s0^2), so d*s1*J is its exact square class.
