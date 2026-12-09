from pathlib import Path
from sympy import Poly,symbols,QQ,sympify
from sympy.polys.agca.extensions import FiniteExtension
import re,ast
r=symbols('r');p=10009
C=[(Poly(3*r**3-6*r**2+9*r-4,r,modulus=p), -r*r/2+2*r-QQ(5,6)),(Poly(12*r**6-48*r**5+95*r**4-104*r**3+78*r**2-36*r+7,r,modulus=p),-12*r**5/35+6*r**4/7-10*r**3/7+29*r**2/35+18*r/35-QQ(1,5))]
seen=0
for line in Path('normalized-guard-strata-343.log').read_text().splitlines():
 m=re.match(r"339 GUARD FIBRE (\d+) (.*) \('A', 'D', 'S', 'Lplus2A'\) (\[.*\])$",line)
 if not m:continue
 q=Poly(sympify(m[2]),r,modulus=p)
 xs=[b for f,b in C if f.rem(q).is_zero]
 assert len(xs)==1
 B=Poly(xs[0],r,domain=QQ)
 B=Poly.from_dict({i:int(c.p)*pow(int(c.q),-1,p)%p for i,c in B.terms()},(r,),modulus=p)
 vals=ast.literal_eval(m[3])
 assert len(vals)==2 and vals[1]=='1'
 b0=Poly(-sympify(vals[0]),r,modulus=p)
 assert (b0-B).rem(q).is_zero
 print('351 full (b,r) match, degree',m[1],flush=True)
 seen+=q.degree()
assert seen==9
