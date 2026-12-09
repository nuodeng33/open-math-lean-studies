#!/usr/bin/env python3
from pathlib import Path
import json,sys
from sympy import Poly,QQ,Rational as Q,symbols
r=symbols('r')
p=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('mf444-a0-rank2-norms.json')
rows,gcd=json.loads(p.read_text())
def gram(v):return Poly.from_list([Q(x) for x in v],r,domain=QQ)
D=Poly(0,r,domain=QQ)
st=[]
for X in rows:
 F=gram(X);D=D.gcd(F);st.append([F.degree(),D.degree()])
assert st==[[174,174],[151,56],[172,16],[149,16],[168,16]]
assert D==gram(gcd).monic() and D.degree()==16
factors=sorted(D.factor_list()[1],key=lambda x:x[0].degree())
assert [(f.degree(),m) for f,m in factors]==[(2,1),(14,1)]
for (f,m),p0 in zip(factors,(5,13)):
 F=f.clear_denoms()[1].primitive()[1]
 G=Poly(F.as_expr(),r,modulus=p0)
 assert G.degree()==F.degree() and G.is_irreducible
 print('448 exact norm factor',F.degree(),'Rabin prime',p0,flush=True)
print('448 MF25_CRITICAL_A0_RANK2_NORM_EVEN')
