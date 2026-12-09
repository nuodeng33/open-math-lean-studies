import re,json
from math import gcd
from functools import reduce
from sympy import Poly,symbols
x=symbols('x')
def parse(z):
 v={}
 for t in z.replace(' - ',' + -').split(' + '):
  const=t
  ex=[]
  for s in ('b','r'):
   m=re.search(rf'{s}(?:\*\*(\d+))?',const)
   ex.append(int(m[1] or 1) if m else 0)
   if m:
    a,b=m.span()
    const=const[:a]+const[b:]
  cc=const.replace('*','').replace(' ','')
  assert '/' not in cc
  v[tuple(ex)]=int((cc if cc not in ('','-') else cc+'1'))
 h=reduce(gcd,v.values())
 return {e:c//h for e,c in v.items()}
from pathlib import Path
from hashlib import sha256
import sys
p=Path(sys.argv[1])
raw=p.read_bytes()
assert sha256(raw).hexdigest()=='2fabafd438c6d6487888f61feea411dcd6f845b42d2d681a119001ec178afc8f'
for G in list(map(parse,json.loads(raw)))[:3]:
 Q={k:v%23 for k,v in G.items() if v%23}
 print(len(Q),max(i for i,j in Q),max(j for i,j in Q))
 for (i,j),v in Q.items():print(i,j,v)
