import json,sys
from pathlib import Path
from collections import defaultdict
from itertools import combinations
from sympy import Poly,symbols,Matrix
q=symbols('q')
R=json.loads(Path(sys.argv[1]).read_text())
p=23
bd=1;rd=2
m=[];N=[]
assert [max(k for i,j,k,c in row) for row in R]==[2,4,4,4,4,6]
for row in R:
 v=defaultdict(int);B=defaultdict(int);T=defaultdict(int)
 for i,j,k,c in row:
  c=int(c);v[k]+=c*bd**i*rd**j
  if i:B[k]+=i*c*bd**(i-1)*rd**j
  if j:T[k]+=j*c*bd**i*rd**(j-1)
 assert all(a%p==0 for a in v.values())
 P=[Poly.from_dict({k:a%p for k,a in V.items()},q,modulus=p) for V in [B,T,{k:a//p for k,a in v.items()}]]
 c=[int(F.nth(max(v)))%p for F in P];N.append(c)
 m.append([g.as_expr() for g in P])
print('481 mod23 original first jets',m,'inf',N,flush=True)
J=Matrix(m); G=Poly(0,q,modulus=p)
for ix in combinations(range(6),3):
 S=Poly(J[list(ix),:].det(),q,modulus=p)
 G=G.gcd(S)
print('481 integral q singular locus',G.factor_list(),flush=True)
Gs=[]
for ix in combinations(range(6),3):
 v=int(Matrix(N)[list(ix),:].det())%p
 if v:Gs.append((ix,v))
print('481 q infinity rank-three minors',Gs,flush=True)

assert G.degree()==0 and ((3,4,5),1) in Gs
print('483 MF25_CRITICAL_A1_B1_R2_FIRST_JETS_CLOSE_ALL_Q')
