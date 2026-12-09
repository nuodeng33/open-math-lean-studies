from pathlib import Path
from sympy import Poly, QQ,symbols
from sympy.polys.agca.extensions import FiniteExtension
import json
D=json.loads(Path('normalized-residuals-323.json').read_text())
b,r=symbols('b r')
P=lambda k:Poly.from_dict({(i,j):QQ(c) for i,j,c in D[k]},(b,r),domain=QQ)
A,L=P('A'),P('Lplus2A')
rproj=Poly(A.resultant(L).as_expr(),r,domain=QQ)
facts=rproj.factor_list()[1]
print('349 exact A,L projection',[(str(q.as_expr()),e) for q,e in facts])
p=10009
for q,e in facts:
 assert e==1
 g=Poly(q.as_expr(),r,modulus=p)
 print('349 characteristic-zero order',q.degree(),'residue degrees',[(r.degree(),i) for r,i in g.factor_list()[1]],flush=True)
for q,e in facts:
 U=FiniteExtension(q)
 from sympy.polys.rings import ring
 K,X=ring('B',U)
 def cv(F):
    cols={}
    for (i,j),c in F.terms():cols.setdefault(i,[]).append((j,c))
    D={}
    for i,ts in cols.items():
     ff=Poly.from_dict({(j,):c for j,c in ts},(r,),domain=QQ).rem(q)
     D[(i,)]=U.convert(ff.as_expr())
    return K.from_dict(D)
 def gcdpol(A,B):
    while B:
     g=U.one/B.LC
     while A and A.degree()>=B.degree():
      A-=B*X**(A.degree()-B.degree())*(A.LC*g)
     A,B=B,A
    return A
 x,y=cv(A),cv(L)
 h=gcdpol(x,y)
 assert h.degree()==1
 b0=-h.get((0,),U.zero)/h.LC
 def ev(P):
    return sum((c*b0**i[0] for i,c in P.items()),U.zero)
 jac=ev(cv(A.diff(b)))*ev(cv(L.diff(r)))-ev(cv(A.diff(r)))*ev(cv(L.diff(b)))
 assert jac
 bp=Poly(str(b0),r,domain=QQ)
 jp=Poly(str(jac),r,domain=QQ)
 g=Poly(q.as_expr(),r,modulus=p)
 def tomod(F):
   return Poly.from_dict({i:int(c.p)*pow(int(c.q),-1,p)%p for i,c in F.terms()},(r,),modulus=p)
 assert tomod(jp).gcd(g).degree()==0
 tomod(bp)
 print('349 center degree',q.degree(),'b(r)',bp.as_expr(),'Jacobian unit at every prime above 10009',flush=True)
import re
from sympy import sympify
all_guard=[Poly(sympify(m[1]),r,modulus=p).monic() for t in Path('normalized-guard-strata-343.log').read_text().splitlines()
           if (m:=re.match(r"339 GUARD FIBRE \d+ (.+) \('A', 'D', 'S', 'Lplus2A'\) ",t))]
expected=[z.monic() for q,e in facts if q.degree()!=2 for z,mu in Poly(q.as_expr(),r,modulus=p).factor_list()[1]]
assert len(all_guard)==5 and set(all_guard)==set(expected)
print('349 all-guard fibers are precisely roots of the exact cubic and sextic')
