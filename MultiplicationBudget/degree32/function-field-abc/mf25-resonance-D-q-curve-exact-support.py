from pickle import load,dump
from flint import fmpq_poly,ctx
ctx.threads=1
A0,G0=load(open('/tmp/mf25-resonance-D-q-curve-norm.pkl','rb'))
def rd(P):
 assert not any(i for i,j in P)
 return fmpq_poly([P.get((0,j),0) for j in range(1+max(j for i,j in P))])
A,G=map(rd,(A0,G0))
assert A.degree()==1270
A=A//A.gcd(A.derivative())
Z=A.gcd(G);T=A//Z
print('exact common norm squarefree degrees all, over guard-projected r, outside:',A.degree(),Z.degree(),T.degree(),flush=True)
def factor(P):
 groups=list(P.numer().factor()[1])
 return [(F.degree(),m,str(F) if F.degree()<12 else '') for F,m in groups],groups
rel=[]
for label,P in [('off guard-projected r',T),('over guard-projected r',Z)]:
 D,X=factor(P);rel.append([(list(F),m) for F,m in X])
 print(label,D,flush=True)
 dump(rel,open('/tmp/mf25-resonance-D-q-curve-exact-support.pkl','wb'))
