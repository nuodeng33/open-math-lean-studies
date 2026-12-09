"""Eliminate t and free a on the rational low-singular W graph."""
from pathlib import Path
from pickle import load,dump
from sys import argv
p=Path(__file__).with_name('mf25-Wzero-z-field-freeze.py').read_text()
exec(p[:p.index('free=argv')])
free=argv[1] if len(argv)>1 else 'k'
_,s0,H=load(open(f'/tmp/mf25-Wzero-lowdet-rational-high-{free}.pkl','rb'))
H={n:{i:Q(*map(fmpq_poly,x)) for i,x in P.items() if fmpq_poly(x[0])} for n,P in H.items()}
def c(x,j,a):
 return {k[:j]+(0,)+k[j+1:]:v for k,v in x.items() if k[j]==a}
def ad(A,B):
 C=A.copy()
 for k,v in B.items():
  z=C.get(k,Q())+v
  if z:C[k]=z
  else:C.pop(k,None)
 return C
def neg(A):return {i:-a for i,a in A.items()}
def mul(A,B):
 C={}
 for i,a in A.items():
  for j,b in B.items():
   k=tuple(x+y for x,y in zip(i,j));z=C.get(k,Q())+a*b
   if z:C[k]=z
   else:C.pop(k,None)
 return C
def pair(A,B,j):
 return ad(mul(c(A,j,1),c(B,j,0)),neg(mul(c(A,j,0),c(B,j,1))))
t1=c(H[17],2,1)
assert t1 and list(t1)==[(0,0,0)]
T={i:pair(H[17],X,2) for i,X in H.items() if i!=17}
a1=c(T[18],0,1);assert a1
R={i:pair(T[18],X,0) for i,X in T.items() if i!=18}
# Carry frozen tau coefficient separately: contract with the g pivot.
B=mul(a1,t1)
def qu(F):
 return trim([E(F.get((0,j,0),Q())) for j in range(max((k[1] for k in F),default=-1)+1)])
c0,c1=Q(),Q()
G=gcd(qu(R[23]),qu(R[19]));G=gcd(G,qu(R[15]))
print('degrees after t and a',[(n,len(qu(u))-1) for n,u in R.items()],'gcd',len(G)-1,flush=True)
HG=gcd(G,qu(B))
print('gcd on a slope',len(HG)-1,flush=True)
print('tau coeff q terms',sorted(B),flush=True)
dump((free,{i:{k:v.data() for k,v in X.items()} for i,X in R.items()},{k:v.data() for k,v in B.items()},[x.a.data() for x in G]),open(f'/tmp/mf25-Wzero-lowdet-rational-project-{free}.pkl','wb'))
L=gcd(qu(a1),qu(c(T[18],0,0)))
print('a-loss slope/intercept common q degree',len(L)-1,flush=True)
if L and len(L)>1:
 def eq(X):return qu(X)
 for i,j in [(23,19),(23,15),(19,15)]:
  L=gcd(L,eq(pair(T[i],T[j],0)))
 print('a-loss all affine compat common q degree',len(L)-1,flush=True)
print('t1 numerator factor degrees',[(w.degree(),m) for w,m in next(iter(t1.values())).n.factor()[1]],flush=True)
