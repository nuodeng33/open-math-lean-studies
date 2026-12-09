import json,sys
from pathlib import Path
from math import gcd
from functools import reduce
from sympy import Poly,symbols
W=json.loads(Path(sys.argv[1]).read_bytes())
S=[]
for X in W:
 g=reduce(gcd,(int(c)for i,j,c in X))
 S.append([(i,j,int(c)//g%23)for i,j,c in X if int(c)//g%23])
raw=json.loads(Path(sys.argv[2]).read_bytes())
raw=[[(i,j,k,int(c)%23) for i,j,k,c in s if int(c)%23]for s in raw]
R=[[pow(x,i,23)for i in range(244)]for x in range(23)]
q=symbols('q')
for a in range(23):
 for b in range(23):
  if any(sum(c*R[a][i]*R[b][j]for i,j,c in P)%23 for P in S):continue
  aa=(-12*a*a*b-12*a*a+24*a*b*b+8*a*b-9*b**4-6*b*b+4*b-1)%23
  tp=(10*a*a-2*a*b**3+9*a*b*b-26*a*b+7*a+6*b**4-16*b**3+24*b*b-12*b+2)%23
  sols=[]
  for W in raw:
   v=[0]*(max(k for i,j,k,c in W)+1)
   for i,j,k,c in W:v[k]=(v[k]+c*R[a][i]*R[b][j])%23
   sols.append(Poly.from_list(v[::-1],q,modulus=23))
  h=Poly(0,q,modulus=23)
  for v in sols:h=h.gcd(v)
  print((a,b),'Ap/Td',aa,tp,'q degree pattern',[v.degree()for v in sols],
        'gcd',h.as_expr(),flush=True)
